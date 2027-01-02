(*  Title:      concept_notation.ML

The notation of concepts.  A symbol or a short name of a concept is not parsed into a constant:
it is parsed into one fixed shape, the trigger, which a term check resolves by the structures in
scope and by types.

Templates.  The key of a template is what its production consists of: its delimiters and its
argument positions, without priorities and layout.  Each key has one syntax constant, whose
name is the key name of the symbol; in one theory one template is in force for a key.

Overloaded syntax.  A symbol that two logical constants share, or that a concept asks for, is
displaced: the productions of its constants leave the grammar, one production of its own takes
their place, and types tell which constant an occurrence is.  A theory keeps a record of the
productions of each symbol, which Sign.syntax tells of each declaration, so that a symbol is
displaced where the second constant is declared, and where a merge of theories brings it.  The
formats of its constants stay in the print tables: a constant prints through the symbol where
the notation that Isabelle would use for it is on that symbol.

Tables.  Each concept has a static notation table: key name ~> terms over \<S>, its own
entries and those that its major parent and its views bring.  Nothing but the structures in
scope says which table a bare symbol or name is read by; no fact is looked at.
*)

signature SUPERSEDING =
sig
  type id = string * serial
  val id_ord: id ord
  type 'a versions
  val empty: 'a versions
  val declare: theory -> (id -> 'a) -> 'a versions -> 'a * 'a versions
  val counting: 'a versions -> 'a list
  val declared_in: theory -> 'a versions -> 'a list
  val merge: 'a versions * 'a versions -> 'a versions
end;

(*What has been declared for one key, each declaration with those that it supersedes.  Nothing
  is ever taken away, so the merge of theories is a union: a declaration counts unless one
  that is kept supersedes it, also where a theory that has not seen the later one is merged in.
  The identity of a declaration is the theory that makes it, by its long name, and a serial.
  Those that count are handed out in the order of their identities*)
structure Superseding: SUPERSEDING =
struct

type id = string * serial;
val id_ord = prod_ord fast_string_ord int_ord;

abstype 'a versions = Versions of (id * (id list * 'a)) list
with

val empty = Versions [];

fun counting' (Versions versions) =
  let val gone = maps (#1 o #2) versions
  in sort (id_ord o apply2 #1) (filter_out (member (op =) gone o #1) versions) end;

fun counting versions = map (#2 o #2) (counting' versions);

fun declared_in thy versions =
  let val name = Context.theory_long_name thy in
    counting' versions |> map_filter (fn ((a, _), (_, x)) => if a = name then SOME x else NONE)
  end;

(*a new declaration, which supersedes those that count*)
fun declare thy make (versions as Versions vs) =
  let
    val id = (Context.theory_long_name thy, serial ());
    val x = make id;
  in (x, Versions ((id, (map #1 (counting' versions), x)) :: vs)) end;

(*an identity always carries the same declaration: the first versions stay where the second
  add none*)
fun merge (versions1 as Versions vs1, Versions vs2) =
  if pointer_eq (vs1, vs2) orelse forall (AList.defined (op =) vs1 o #1) vs2 then versions1
  else Versions (AList.merge (op =) (K true) (vs1, vs2));

end;

end;


(*A cache of values computed from a theory, by key: a value stays valid while the theory data
  that it is computed from, its stamp, are the same (eq_dep); Generation_Cache keeps the values
  asked for lately.  f gets the cached function, for its recursive calls.*)
functor Theory_Cache(type dep val eq_dep: dep * dep -> bool) =
struct

structure Cache = Generation_Cache(structure Key = Symtab.Key type dep = dep val eq_dep = eq_dep);

fun make limit (stamp: theory -> dep)
    (f: (theory -> string -> 'a) -> theory -> string -> 'a) : theory -> string -> 'a =
  let
    val cache = Cache.make limit;
    fun cached thy k =
      let val s = stamp thy in
        (case Cache.lookup cache (k, s) of
          SOME v => v
        | NONE => let val v = f cached thy k in Cache.insert cache [((k, s), v)]; v end)
      end;
  in cached end;

end;


signature CONCEPT_NOTATION =
sig
  val trigger_head: string
  val trigger: string -> term -> term
  val dest_trigger: term -> (string * term) option
  datatype slot = Term_Slot | Binder_Slot | Delimiter of string
  type key = slot list
  val key_of_xprod: Syntax_Ext.xprod -> key
  val key_name: key -> string
  val written: key -> string
  type template =
   {key: key, xsymbs: Syntax_Ext.xsymb list, priorities: int list, priority: int}
  val template_text: string -> Syntax_Ext.xsymb list -> string
  datatype owner = Of_Annotation | Of_Constant of string
  type registration =
   {template: template, theory: string, owner: owner, pos: Position.T, asked: bool,
    originals: string list, indexed: string list}
  val registration: theory -> string -> registration option
  val overloaded_syntax: bool Config.T
  val recorded: theory -> string -> Syntax_Ext.xprod list
  val complete: theory -> bool
  val grammar_passes: theory -> int
  val merge_warning_text: (string * registration * registration) list -> string option
  val displaced_warning_text: theory -> (key * registration) list -> Syntax_Ext.xprod list ->
    string option
  val concept_of_written_type: Proof.context -> typ -> string option
  val alias_error_text: local_theory -> {kind: string, binding: binding, name: string} -> string option
  val alias_warning_text: local_theory -> {kind: string, binding: binding, name: string} -> string option
  val is_template: theory -> string -> bool
  val register_template: Proof.context -> {name: string, typ: typ, mixfix: mixfix} -> theory ->
    {key: string, own: template, in_force: registration} * theory
  val is_name_key: theory -> string -> bool
  val add_name_key: string -> theory -> theory
  val is_symbol_key: string -> bool
  val structure_of: theory -> string -> term
  val block_structures: Proof.context -> (string * term) list
  type id = {theory: string, build: int}
  type own = {key: string, term: term, id: id}
  val own_entries: theory -> string -> own list
  val declare_own: {concept: string, key: string, term: term} -> theory -> theory
  val declare_notation: {concept: string, name: string, term: term, mixfix: mixfix} ->
    theory -> theory
  datatype category = Own | Major | View of string | Edge | Assumption
  type entry =
   {key: string, term: term, pattern: typ, category: category, concept: string, id: id option}
  val table: theory -> string -> entry list
  val table_in: Proof.context -> string -> entry list
  type structure_term = {term: term, copies: (term * term) list}
  val written_structure: structure_term -> term
  val read_structure: Proof.context -> typ list -> typ -> term -> structure_term
  type mark_origin = {meaning: term, pos: Position.T, consts: Consts.T option}
  datatype origin = Block | Marked of mark_origin list
  type source = {structure_term: structure_term, concepts: string list, origin: origin}
  val sources: Proof.context -> source list
  type candidate =
   {term: term, source: int option, concept: string option, entry: entry option,
    from: unit -> string, wrapped: (term * string) option}
  val pattern_of: candidate -> typ
  val candidates: Proof.context -> bool -> candidate list -> source list -> string ->
    candidate list * term list
  datatype examined = Decided of int | Refined of typ | Waiting
  val examine: theory -> string -> candidate list -> typ -> examined
  val type_fit_reading: Proof.context -> Proof.context
  val read_search_pattern: Proof.context -> string ->
    (term * (indexname * {candidates: term list, emptyset_index: bool}) list) list
  val folding: bool Config.T
  val key_annotation: theory -> string -> string option -> (string -> string) -> string
  val key_text: theory -> string -> string option -> string
  val notations: Proof.context -> {names: bool} -> (string * candidate list) list
  val key_lines: Proof.context -> string * candidate list -> string list
  val abbrevs: Proof.context -> (indexname * term) list
  val abbrevs_lines: Proof.context -> (indexname * term) list -> string list
  val notation_lines: Proof.context -> {names: bool} -> string list
  val notations_text: Proof.context -> {names: bool} -> string
  val separate_terms: int list -> Proof.context -> Proof.context
  type unmarked_structure =
   {concept: string, structure_term: term, concept_type: typ option, premise: bool,
    keys: (string * string list) list}
  val unmarked_structures: Proof.context -> (string * term list) list -> unmarked_structure list
  val unmarked_structure_warning: bool Config.T
  val unmarked_structure_hint: bool Config.T
  val refuse_structure_in_for: Proof.context -> string -> (binding * string option * mixfix) list -> unit
  val setup: theory -> theory
end;

structure Concept_Notation: CONCEPT_NOTATION =
struct

(** the trigger **)

(*Pure.concept_notation $ Abs (binder, _, body) $ arguments, the binder giving the key name: the
  body is Bound 0 where no structure is written, Bound 0 $ v where Isabelle reads the bare name as
  the free variable v (2.2), the marker concept_original for the \<emptyset> index, else the
  written structure, under this abstraction; only in printing, the marker concept_by_name applied
  to an original constant, which prints the constant by its name (8.4)*)

val trigger_head = \<^const_name>\<open>Pure.concept_notation\<close>;

(*a symbol has the name of a syntax constant, which no identifier has*)
val is_symbol_key = String.isPrefix "_";

(*the payload of the key with the body; its binder gives the key by a name that is no variable
  name (2.2): a symbol's key name as it is, "_name_" before a name key; no symbol key name starts
  with "_name_" (key_name)*)
val name_binder_prefix = "_name_";
fun payload key T body =
  Abs (if is_symbol_key key then key else name_binder_prefix ^ key, T, body);
fun payload_key x = the_default x (try (unprefix name_binder_prefix) x);

fun trigger key body = Const (trigger_head, dummyT) $ payload key dummyT body;

(*as a parse translation returns it: marked, so that decode_term reports no entity for it*)
fun parsed_trigger key body pos =
  Syntax.const "_constrain" $
    (Const (Lexicon.mark_const trigger_head, dummyT) $ payload key dummyT body) $ pos;

fun dest_trigger (Const (c, _) $ Abs (x, _, body)) =
      if c = trigger_head then SOME (payload_key x, body) else NONE
  | dest_trigger _ = NONE;

(*a trigger applied to arguments: the constraint around the trigger, its key and body, the
  arguments*)
fun dest_trigger_comb t =
  (case strip_comb t of
    (c as Const ("_type_constraint_", _), u :: args) =>
      Option.map (fn kb => (SOME c, kb, args)) (dest_trigger u)
  | (h, u :: args) => Option.map (fn kb => (NONE, kb, args)) (dest_trigger (h $ u))
  | _ => NONE);


(* the forms of an occurrence *)

(*the implicit form x * y, the \<emptyset> index x *\<^sub>\<emptyset> y (what the type has of its own), the explicit
  form x *\<^bsub>s\<^esub> y with what it writes*)
datatype 's form = Implicit_Form | Emptyset_Index | Explicit_Form of 's;

val concept_original = \<^const_name>\<open>concept_original\<close>;
val concept_by_name = \<^const_name>\<open>concept_by_name\<close>;

(*the form of the body of a trigger payload, a written structure out of the abstraction; the
  printer has marked the marker (Syntax_Phases.mark_atoms)*)
fun form_of_body (Bound 0) = Implicit_Form
  | form_of_body (Bound 0 $ _) = Implicit_Form
  | form_of_body (body as Const (c, _)) =
      if c = concept_original orelse c = Lexicon.mark_const concept_original then Emptyset_Index
      else Explicit_Form body
  | form_of_body body = Explicit_Form (Term.incr_boundvars ~1 body);

(*the free variable that the trigger of a bare name carries where Isabelle reads the name as one
  (2.2), at the place of the trigger: bound where a command closed over it before the check*)
fun carried_variable (Bound 0 $ v) = SOME (Term.incr_boundvars ~1 v)
  | carried_variable _ = NONE;

(*the body of a trigger of type T*)
fun body_of_form _ Implicit_Form = Bound 0
  | body_of_form T Emptyset_Index = Const (concept_original, T)
  | body_of_form _ (Explicit_Form s) = Term.incr_boundvars 1 s;

fun is_emptyset_index Emptyset_Index = true
  | is_emptyset_index _ = false;

fun map_form _ Implicit_Form = Implicit_Form
  | map_form _ Emptyset_Index = Emptyset_Index
  | map_form f (Explicit_Form s) = Explicit_Form (f s);



(** keys of templates **)

datatype slot = Term_Slot | Binder_Slot | Delimiter of string;
type key = slot list;

(*the nonterminal of the structure that a symbol is written with*)
val concept_index = \<^nonterminal>\<open>concept_index\<close>;

val index_nonterminals = ["index", concept_index];
val binder_nonterminals = ["idt", "idts", "pttrn", "pttrns"];

fun is_index_argument (Syntax_Ext.Argument (s, _)) = member (op =) index_nonterminals s
  | is_index_argument _ = false;

(*a slot of bound variables differs from a slot of terms; an index is no part of the key*)
fun key_of_xprod (Syntax_Ext.XProd (_, xsymbs, _, _)) : key =
  xsymbs |> map_filter
    (fn Syntax_Ext.Delim d => SOME (Delimiter d)
      | arg as Syntax_Ext.Argument (s, _) =>
          if is_index_argument arg then NONE
          else if member (op =) binder_nonterminals s then SOME Binder_Slot
          else SOME Term_Slot
      | _ => NONE);

fun is_delimiter (Delimiter _) = true
  | is_delimiter _ = false;

fun slot_ord (Delimiter d1, Delimiter d2) = fast_string_ord (d1, d2)
  | slot_ord slots =
      let fun rank Term_Slot = 0 | rank Binder_Slot = 1 | rank (Delimiter _) = 2
      in int_ord (apply2 rank slots) end;

structure Key_Table = Table(type key = key val ord = list_ord slot_ord);

fun is_binder_key (key: key) = member (op =) key Binder_Slot;

(*the priorities of the arguments of a production, the index left out*)
fun argument_priorities (Syntax_Ext.XProd (_, xsymbs, _, _)) =
  xsymbs |> map_filter
    (fn arg as Syntax_Ext.Argument (_, p) => if is_index_argument arg then NONE else SOME p
      | _ => NONE);

fun production_priority (Syntax_Ext.XProd (_, _, _, p)) = p;


(* key names *)

(*The name of a key is injective in the key.  A delimiter that is one Isabelle symbol has the
  name of the symbol; the usual ASCII operators have fixed words; an ASCII word ends with one
  prime; anything else is in hexadecimal and ends with two primes, as does a symbol named like
  one of the fixed words.*)

val operator_words =
 [("*", "star"), ("+", "plus"), ("-", "minus"), ("/", "slash"), ("=", "eq"), ("<", "less"),
  (">", "greater"), ("(", "lparen"), (")", "rparen"), ("[", "lbrack"), ("]", "rbrack"),
  ("{", "lbrace"), ("}", "rbrace"), (":", "colon"), (";", "semicolon"), (",", "comma"),
  (".", "dot"), ("!", "bang"), ("?", "query"), ("@", "at"), ("#", "hash"), ("$", "dollar"),
  ("%", "percent"), ("^", "hat"), ("&", "amp"), ("|", "bar"), ("~", "tilde"), ("'", "prime"),
  ("\"", "quote"), ("`", "backquote"), ("\\", "backslash"), ("_", "underscore"),
  (":=", "coloneq"), ("==", "eqeq"), ("<=", "lesseq"), (">=", "greatereq"), ("~=", "noteq"),
  ("->", "arrow"), ("=>", "darrow"), ("<-", "larrow"), ("<->", "lrarrow"),
  ("::", "coloncolon"), ("..", "dotdot"), ("||", "barbar"), ("&&", "ampamp"),
  ("++", "plusplus"), ("--", "minusminus"), ("**", "starstar"), ("//", "slashslash"),
  ("<<", "lessless"), (">>", "greatergreater"), ("^^", "hathat"), ("@@", "atat"),
  ("##", "hashhash")];

val reserved_words = "X" :: "B" :: map #2 operator_words;

fun is_alphanumeric s = forall (fn c => Symbol.is_ascii_letter c orelse Symbol.is_ascii_digit c)
  (raw_explode s);

fun hexadecimal s =
  let fun hex c = StringCvt.padLeft #"0" 2 (Int.fmt StringCvt.HEX (ord c))
  in "x" ^ implode (map (String.map Char.toLower o hex) (raw_explode s)) ^ "''" end;

fun delimiter_name d =
  (case AList.lookup (op =) operator_words d of
    SOME word => word
  | NONE =>
      (case map Symbol.decode (Symbol.explode d) of
        [Symbol.Sym name] =>
          if not (is_alphanumeric name) then hexadecimal d
          else if member (op =) reserved_words name then name ^ "''"
          else name
      | _ =>
          if is_alphanumeric d andalso Symbol.is_ascii_identifier d then d ^ "'"
          else hexadecimal d));

fun slot_name Term_Slot = "X"
  | slot_name Binder_Slot = "B"
  | slot_name (Delimiter d) = delimiter_name d;

(*no key name starts with "_name_" (payload)*)
fun key_name (key: key) =
  (case key of
    [Term_Slot, Delimiter d, Term_Slot] => "_infix_" ^ delimiter_name d
  | [Delimiter d, Term_Slot] => "_prefix_" ^ delimiter_name d
  | [Term_Slot, Delimiter d] => "_postfix_" ^ delimiter_name d
  | [Delimiter d] => "_const_" ^ delimiter_name d
  | [Delimiter d, Binder_Slot, Delimiter ".", Term_Slot] => "_binder_" ^ delimiter_name d
  | _ => "_mixfix_" ^ space_implode "_" (map slot_name key));

(*the index of a form, a written structure given as text*)
fun index_text Implicit_Form = ""
  | index_text Emptyset_Index = "\<^sub>\<emptyset>"
  | index_text (Explicit_Form s) = "\<^bsub>" ^ s ^ "\<^esub>";

(*A notation as a message quotes it: the symbol itself where the template is an infix, a
  prefix, a postfix or has no argument; else its delimiters with _ for each argument.  An index
  is written where the template has it: after the first delimiter.*)
fun written_with (form: string form) (key: key) =
  let
    val index = index_text form;
    fun symbol d = Syntax_Ext.escape d ^ index;
  in
    (case key of
      [Term_Slot, Delimiter d, Term_Slot] => symbol d
    | [Delimiter d, Term_Slot] => symbol d
    | [Term_Slot, Delimiter d] => symbol d
    | [Delimiter d] => symbol d
    | _ =>
        let
          val opening =
            member (op =) ["(", "[", "{", "\<lbrakk>", "\<langle>", "\<llangle>", "\<lparr>"];
          val closing =
            member (op =)
              [")", "]", "}", "\<rbrakk>", "\<rangle>", "\<rrangle>", "\<rparr>", ",", ";", "."];
          fun join _ [] = ""
            | join first (a :: rest) =
                let
                  val (text, first') =
                    (case a of
                      Delimiter d => (if first then d ^ index else d, false)
                    | _ => ("_", first));
                  val space =
                    (case rest of
                      [] => ""
                    | b :: _ =>
                        if (case a of Delimiter d => opening d | _ => false) orelse
                          (case b of Delimiter d => closing d | _ => false)
                        then "" else " ");
                in text ^ space ^ join first' rest end;
        in join true key end)
  end;

val written = written_with Implicit_Form;



(** templates **)

(*a template: its key; the symbols of its annotation, an argument as Syntax_Ext.read_mfix gives
  it, without nonterminal and priority; the priorities of its arguments and of the whole.  The
  index is in none of them*)
type template =
 {key: key, xsymbs: Syntax_Ext.xsymb list, priorities: int list, priority: int};

(*the template of a production, its index left out*)
fun production_template (xprod as Syntax_Ext.XProd (_, xsymbs, _, _)) : template =
 {key = key_of_xprod xprod,
  xsymbs =
    filter_out is_index_argument xsymbs
    |> map (fn Syntax_Ext.Argument _ => Syntax_Ext.Argument ("", 0) | xsymb => xsymb),
  priorities = argument_priorities xprod, priority = production_priority xprod};

fun same_precedence (t1: template, t2: template) =
  #priorities t1 = #priorities t2 andalso #priority t1 = #priority t2;

(*an index right after the first delimiter*)
fun insert_index xsymbs =
  let val (xsymbs1, xsymbs2) = chop_prefix (fn Syntax_Ext.Delim _ => false | _ => true) xsymbs
  in xsymbs1 @ take 1 xsymbs2 @ Syntax_Ext.Argument ("index", 1000) :: drop 1 xsymbs2 end;

(*without blocks and breaks, as messages quote a template (2.7)*)
fun without_layout xsymbs =
  xsymbs |> map_filter
    (fn Syntax_Ext.Bg _ => NONE
      | Syntax_Ext.En => NONE
      | Syntax_Ext.Brk 0 => NONE
      | Syntax_Ext.Brk n => SOME (Syntax_Ext.Space (Symbol.spaces (Int.abs n)))
      | xsymb => SOME xsymb);

(*the text that Syntax_Ext.read_mfix reads as these symbols, with their blocks and breaks, and
  with the text index for an index; two delimiters next to each other are kept apart*)
fun template_text index xsymbs =
  let
    fun property a b = Properties.print_eq (a, cartouche b);
    fun markup_text (a, props) =
      if a = Markup.notationN then
        (case map_filter (Properties.get props) [Markup.kindN, Markup.nameN] of
          [] => [Markup.notationN]
        | words => [property Markup.notationN (implode_space words)])
      else property Markup.markupN a :: map (uncurry property) props;
    fun flag a b = if b then [a] else [];
    fun block_text ({markup, open_block, consistent, unbreakable, indent}: Syntax_Ext.block) =
      "(" ^ cartouche (implode_space
        (maps markup_text markup @ flag Markup.open_blockN open_block @
          flag Markup.consistentN consistent @ flag Markup.unbreakableN unbreakable @
          (if indent = 0 then [] else [property Markup.indentN (Value.print_int indent)])));
    fun text (Syntax_Ext.Delim d) = Syntax_Ext.escape d
      | text (arg as Syntax_Ext.Argument _) = if is_index_argument arg then index else "_"
      | text (Syntax_Ext.Space s) = s
      | text (Syntax_Ext.Brk n) = if n < 0 then "//" else "/" ^ Symbol.spaces n
      | text (Syntax_Ext.Bg block) = block_text block
      | text Syntax_Ext.En = ")";
    fun texts (Syntax_Ext.Delim d :: (rest as Syntax_Ext.Delim _ :: _)) =
          Syntax_Ext.escape d :: "' " :: texts rest
      | texts (xsymb :: rest) = text xsymb :: texts rest
      | texts [] = [];
  in implode (texts xsymbs) end;


(* the productions of a key *)

val logicT = Type ("logic", []);
val indexT = Type (concept_index, []);

fun first_delimiter (key: key) =
  (case find_index is_delimiter key of ~1 => length key | i => i);

(*the arguments of a symbol's own syntax constant for these operands: the index comes right after
  the first delimiter, and first in a section, which has fewer operands than the key has slots*)
fun with_index (key: key) index operands =
  let
    val is_section = length operands < length (filter_out is_delimiter key);
    val (args1, args2) = chop (if is_section then 0 else first_delimiter key) operands;
  in args1 @ index :: args2 end;

(*the syntax declarations of a template, the index as with_index puts it: an infix has a section
  too, where the parenthesis and the symbol are two delimiters, so that "(-" is no keyword;
  before it its section without an index as one delimiter, as Pure's infixes have it, for beside
  an infix of Pure "(\<otimes>)" is one token*)
fun declarations ({key, xsymbs, priorities, priority}: template) =
  let
    val name = key_name key;
    val argTs = key |> map_filter
      (fn Term_Slot => SOME logicT | Binder_Slot => SOME (Type ("idts", [])) | Delimiter _ => NONE);
    val text = template_text "_" (insert_index xsymbs);
    val main =
      (name, with_index key indexT argTs ---> logicT,
        Mixfix (Input.string text, with_index key 1000 priorities, priority, Position.no_range));
    val section =
      (case key of
        [Term_Slot, Delimiter d, Term_Slot] =>
          [(name, logicT,
            Mixfix (Input.string ("'(" ^ Syntax_Ext.escape d ^ "')"), [], 1000,
              Position.no_range)),
           (name, indexT --> logicT,
            Mixfix (Input.string ("'(' " ^ Syntax_Ext.escape d ^ "_')"), [1000], 1000,
              Position.no_range))]
      | _ => []);
  (*the printer tries the formats of a constant in the reverse order of declaration, and a format
    with fewer arguments takes the head of a longer application: the sections go first, as with
    Pure's own infixes*)
  in section @ [main] end;


(* parse translations *)

(*the body that an index argument writes: none is the bound variable of the trigger; the marker
  is marked, so that decode_term reports no entity for it*)
fun dest_index (Const ("_concept_noindex", _)) = SOME (Bound 0)
  | dest_index (Const ("_concept_original", _)) = SOME (Const (Lexicon.mark_const concept_original, dummyT))
  | dest_index (Const ("_concept_index", _) $ r) = SOME r
  | dest_index _ = NONE;

(*the first argument is the position of the delimiters (Syntax_Phases.Head_Position); among the
  others the index is found by its shape, so a section and arguments added outside are fine; a
  section without an index is the implicit form*)
fun template_tr name binder _ (pos :: args) =
      let
        val (body, args') =
          (case chop_prefix (is_none o dest_index) args of
            (args1, index :: args2) => (the (dest_index index), args1 @ args2)
          | (_, []) => (Bound 0, args));
        val head = parsed_trigger name body pos;
        (*as Syntax_Trans.mk_binder_tr: one layer for each variable, nested with an atom, the key's
          syntax constant (translated away in t), so that no binder captures the structure*)
        val layer = Syntax.const name;
        fun binder_tr (Const ("_idts", _) $ idt $ idts) t = binder_tr idt (binder_tr idts t)
          | binder_tr x t = layer $ Syntax_Trans.abs_tr [x, t];
      in
        (case (binder, args') of
          (true, idts :: t :: more) =>
            Term.list_comb (Term.subst_atomic [(layer, head)] (binder_tr idts t), more)
        | (true, _) => raise TERM ("concept binder: " ^ name, args)
        | (false, _) => Term.list_comb (head, args'))
      end
  | template_tr name _ _ [] = raise TERM ("concept notation: " ^ name, []);

(*one stamp for all templates and original constants: the translation of a key or of a constant
  is the same in every theory*)
val concept_stamp = stamp ();

(*not by Sign.syntax, whose declarations are those of others (Sign.Syntax_Declarations)*)
fun add_productions (templates: template list) thy =
  let
    val ctxt = Proof_Context.init_global thy;
    fun translation ({key, ...}: template) =
      let val name = key_name key
      in Syntax_Ext.stamp_trfun concept_stamp (name, template_tr name (is_binder_key key)) end;
  in
    thy |> Sign.map_syn
     (Syntax.update_const_gram ctxt true (Sign.logical_types thy) Syntax.mode_default
        (maps declarations templates) #>
      Syntax.update_trfuns ctxt ([], map translation templates, [], []))
  end;


(* the registry *)

(*whether the symbols that constants share are overloaded: read from the theory whose grammar
  changes*)
val overloaded_syntax =
  Attrib.setup_config_bool \<^binding>\<open>overloaded_syntax\<close> (K true);

(*what the template in force of a key is taken from: an annotation, of a package or of the
  attribute notation_precedence, or the notation of a displaced constant*)
datatype owner = Of_Annotation | Of_Constant of string;

(*pos: where that annotation was written, none for a displaced constant; asked:
  whether a package asked for the symbol, which then stays also without a constant; originals:
  the displaced constants; indexed: the displaced indexed constants*)
type registration =
 {template: template, theory: string, owner: owner, pos: Position.T, asked: bool,
  originals: string list, indexed: string list};

fun merge_registration (r1: registration, r2: registration) : registration =
 {template = #template r1, theory = #theory r1, owner = #owner r1, pos = #pos r1,
  asked = #asked r1 orelse #asked r2,
  originals = Library.union (op =) (#originals r1) (#originals r2),
  indexed = Library.union (op =) (#indexed r1) (#indexed r2)};

(*the registry: each key name with its registration*)
structure Templates = Theory_Data
(
  type T = registration Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.join (fn _ => fn (r1, r2) =>
    if pointer_eq (r1, r2) then raise Symtab.SAME else merge_registration (r1, r2));
);

(*the theory whose grammar has been put right at its beginning (2.7); a slot of its own, so that
  marking a theory leaves the registry as it is*)
structure Tidied = Theory_Data
(
  type T = string;
  val empty = "";
  fun merge _ = "";
);

val registry = Templates.get;
val map_registry = Templates.map;

val registration = Symtab.lookup o registry;
val is_template = Symtab.defined o registry;
fun the_key thy key_name = #key (#template (the (registration thy key_name)));


(* passes over the grammar *)

(*the passes that a theory has made over its whole grammar, with its name: none in a theory that
  imports it*)
structure Grammar_Passes = Theory_Data
(
  type T = string * int;
  val empty = ("", 0);
  fun merge _ = ("", 0);
);

fun grammar_passes thy =
  let val (name, n) = Grammar_Passes.get thy
  in if name = Context.theory_long_name thy then n else 0 end;

(*Every such pass is made and counted here.  f: the productions found, and the grammar without
  them or as it was*)
fun pass_over_grammar f thy =
  let
    val syn = Sign.syntax_of thy;
    val (xprods, syn') = f syn;
    val thy' = thy
      |> not (pointer_eq (syn, syn')) ? Sign.map_syn (K syn')
      |> Grammar_Passes.put (Context.theory_long_name thy, grammar_passes thy + 1);
  in (xprods, thy') end;


(* existing notation of a key *)

fun term_level (Syntax_Ext.XProd (lhs, _, _, _)) =
  member (op =) ["logic", "prop'", "prop", "aprop", "any"] lhs;

fun target (Syntax_Ext.XProd (_, _, c, _)) = c;

(*the target of an indexed production of Isabelle: \<^indexed>\<^const>c gives c*)
val indexed_prefix = Lexicon.mark_indexed "";

fun dest_indexed c =
  if String.isPrefix indexed_prefix c
  then try Lexicon.unmark_const (unprefix indexed_prefix c) else NONE;

(*the declared type of a constant, also of an abbreviation*)
fun const_type thy = Consts.type_scheme (Sign.consts_of thy);

(*a logical constant, plain or indexed, at the target of a production*)
fun target_const xprod =
  (case try Lexicon.unmark_const (target xprod) of
    SOME c => SOME c
  | NONE => dest_indexed (target xprod));

(*the constants of Pure's own notation are never displaced*)
fun reserved c = Long_Name.qualifier c = "Pure";

(*a production that gives a proposition of Pure or takes one as an argument: a symbol's own
  productions, which are of terms (declarations), cannot read its text*)
fun on_propositions (Syntax_Ext.XProd (lhs, xsymbs, _, _)) =
  let val is_prop = member (op =) ["prop", "prop'", "aprop"] in
    is_prop lhs orelse exists (fn Syntax_Ext.Argument (s, _) => is_prop s | _ => false) xsymbs
  end;

(*a production whose constant a symbol can have: of a logical constant that is not reserved, and
  not on propositions*)
fun is_displaceable xprod =
  (case target_const xprod of
    SOME c => not (reserved c orelse on_propositions xprod)
  | NONE => false);

(*the productions of the grammar at the level of terms that satisfy pred, latest first*)
fun existing_productions pred =
  pass_over_grammar (fn syn =>
    (Syntax.get_xprods (fn xprod => term_level xprod andalso pred xprod) syn, syn));

(*the infix key of which a production with this key is a section, as a constant has it in a
  declaration of its own: (d) as one delimiter; or, for an indexed infix, "(d" and ")" around
  its index*)
fun section_infix (key: key) =
  (case
    (case key of
      [Delimiter s] => try (unsuffix ")" o unprefix "(") s
    | [Delimiter s, Delimiter ")"] => try (unprefix "(") s
    | _ => NONE)
   of
    NONE => NONE
  | SOME "" => NONE
  | SOME d => SOME [Term_Slot, Delimiter d, Term_Slot]);

(*the constant of a production added to those that a registration has, or removed*)
fun map_constant f xprod
    ({template, theory, owner, pos, asked, originals, indexed}: registration) : registration =
  let
    val (originals', indexed') =
      (case (try Lexicon.unmark_const (target xprod), dest_indexed (target xprod)) of
        (SOME c, _) => (f c originals, indexed)
      | (NONE, SOME c) => (originals, f c indexed)
      | (NONE, NONE) => (originals, indexed));
  in
   {template = template, theory = theory, owner = owner, pos = pos, asked = asked,
    originals = originals', indexed = indexed'}
  end;

val add_constant = map_constant (insert (op =));
val remove_constant = map_constant (remove (op =));

(*whether the constant of a production is one that a registration has*)
fun has_constant ({originals, indexed, ...}: registration) xprod =
  (case try Lexicon.unmark_const (target xprod) of
    SOME c => member (op =) originals c
  | NONE =>
      (case dest_indexed (target xprod) of
        SOME c => member (op =) indexed c
      | NONE => false));

(*what lookup has for the symbols that a production or a format with this key can belong to: the
  symbol with the key, and for a section its infix*)
fun symbols_at lookup key = map_filter lookup (key :: the_list (section_infix key));

(*whether the constant of a production with this key is on the displaced symbol of the key*)
fun is_displaced thy (key, xprod) =
  exists (fn reg => has_constant reg xprod) (symbols_at (registration thy o key_name) key);


(* the record of overloaded syntax *)

(*ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md, cited as OS*)

(*The productions of each symbol, by its key name, that were declared and not removed, at the
  level of terms and whatever their target, latest first: also those of constants on a displaced
  symbol, which are in no grammar.  Not a symbol's own productions, nor the sections of infixes.
  In a merge those of an earlier import are the earlier ones.*)
structure Recorded = Theory_Data
(
  type T = Syntax_Ext.xprod list Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.join (fn _ => fn (xprods1, xprods2) =>
    if pointer_eq (xprods1, xprods2) then raise Symtab.SAME
    else
      (case subtract (op =) xprods1 xprods2 of
        [] => raise Symtab.SAME
      | more => more @ xprods1));
);

val recorded = Symtab.lookup_list o Recorded.get;
val record_production = Recorded.map o Symtab.insert_list (op =);

(*Whether nothing is left to do for the grammar of a theory: the record agrees with it, every
  symbol that constants share is displaced, and no production of a constant stands beside a
  displaced symbol.  Read from each parent: a merge does not see a parent that has no entry,
  that is, a theory without the package.*)
structure Complete = Theory_Data
(
  type T = bool;
  val empty = false;
  fun merge (b1, b2) = b1 andalso b2;
);

val complete = Complete.get;

(*the record read off the grammar; the productions of constants on displaced symbols are kept*)
fun rebuild_record thy =
  let
    val kept =
      Symtab.build (registry thy |> Symtab.fold (fn (name, reg) =>
        (case filter (has_constant reg) (recorded thy name) of
          [] => I
        | xprods => Symtab.update (name, xprods))));
    fun add xprod =
      let val key = key_of_xprod xprod in
        if is_some (section_infix key) then I
        else Symtab.insert_list (op =) (key_name key, xprod)
      end;
    val (xprods, thy') = existing_productions (not o is_template thy o target) thy;
  in Recorded.put (fold_rev add xprods kept) thy' end;

(*the production of a declaration that the record looks at, with its key: an infix has its section
  before it*)
fun declared_production ctxt thy (decl as (_, _, mx)) =
  if Mixfix.is_empty mx then NONE
  else
    let
      val Syntax_Ext.Syn_Ext {xprods, ...} =
        Mixfix.syn_ext_consts ctxt (Sign.logical_types thy) [decl];
      val xprod = List.last xprods;
    in if term_level xprod then SOME (key_of_xprod xprod, xprod) else NONE end;

(*the registration of a symbol whose productions are these, of logical constants only, latest
  first: the earliest is in force*)
fun shared_registration thy xprods : registration =
  let val earliest = List.last xprods in
   {template = production_template earliest, theory = Context.theory_long_name thy,
    owner = Of_Constant (the (target_const earliest)), pos = Position.none, asked = false,
    originals = [], indexed = []}
  end
  |> fold_rev add_constant xprods;

(*whether two logical constants share the symbol with these productions, and nothing else has it
  (OS 2.3)*)
fun is_shared (xprods as _ :: _ :: _) =
      forall is_displaceable xprods andalso
      (case distinct (op =) (map target_const xprods) of _ :: _ :: _ => true | _ => false)
  | is_shared _ = false;

(*The registration that the record of a symbol calls for, where the theory has another (OS 2.3):
  every constant with a production of a displaced symbol is on it; with share, a symbol that
  constants share is displaced.*)
fun due_registration thy share (name, xprods) =
  (case registration thy name of
    SOME reg =>
      (case filter (fn x => is_displaceable x andalso not (has_constant reg x)) xprods of
        [] => NONE
      | joining => SOME (fold_rev add_constant joining reg))
  | NONE => if share andalso is_shared xprods then SOME (shared_registration thy xprods) else NONE);


(* displacing *)

(*the productions of templates as the grammar has them*)
fun productions thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val types = Sign.logical_types thy;
  in
    fn template =>
      let val Syntax_Ext.Syn_Ext {xprods, ...} =
        Mixfix.syn_ext_consts ctxt types (declarations template)
      in xprods end
  end;

(*Whether the registrations of the keys names displace a production of the grammar (2.6, 2.7,
  indexed plan 3.3): one of the key, or a section of it, whose constant the registration has; for
  the keys named in changed, one whose target is the key's syntax constant but which is not of the
  template in force, as a merge with an import whose template of the key differs brings.  The key
  of each production is looked up, not each key tried.  Registering, a declaration and the
  beginning of a theory all remove these.*)
fun displacing thy names changed =
  let
    val regs = map (the o registration thy) names;
    val by_key = Key_Table.make (map (fn reg as {template, ...} => (#key template, reg)) regs);
    val own_productions = productions thy;
    val in_force =
      Symtab.make (changed |> map (fn name =>
        (name, own_productions (#template (the (registration thy name))))));
  in
    fn xprod =>
      term_level xprod andalso
      (if is_some (target_const xprod) then
        exists (fn reg => has_constant reg xprod)
          (symbols_at (Key_Table.lookup by_key) (key_of_xprod xprod))
       else
        (case Symtab.lookup in_force (target xprod) of
          SOME xprods => not (member (op =) xprods xprod)
        | NONE => false))
  end;

(*where the index sits among the arguments of an indexed production, and of the left side of the
  parse rule it brings (syntax_ext.ML:386-392)*)
fun index_shape (Syntax_Ext.XProd (_, xsymbs, _, _)) =
  map_filter (fn arg as Syntax_Ext.Argument _ => SOME (is_index_argument arg) | _ => NONE) xsymbs;

fun rule_shape (Ast.Appl (_ :: args), _) =
      map (fn Ast.Appl [Ast.Constant "_index", _] => true | _ => false) args
  | rule_shape _ = [];

(*The grammar without what the registrations displace, and without the parse and print rules of
  displaced indexed productions that no remaining production brings (identical rules are stored
  once).  The formats of plain constants stay, for they say how Isabelle would print the constant
  (original_notation).  With the productions removed.*)
fun remove_displaced names changed thy =
  let
    val syn = Sign.syntax_of thy;
    val (removed, thy1) = thy
      |> pass_over_grammar (Syntax.remove_xprods {keep_formats = Lexicon.is_const o target}
          (displacing thy names changed));
    val targets = distinct (op =) (filter (is_some o dest_indexed) (map target removed));
    val (staying, thy2) =
      if null targets then ([], thy1)
      else existing_productions (member (op =) targets o target) thy1;
    fun brought t r = exists (fn x => target x = t andalso index_shape x = rule_shape r) staying;
    val rules =
      targets |> maps (fn t => filter_out (brought t) (Syntax.parse_rules syn t))
      |> map Syntax.Parse_Print_Rule;
  in
    (removed,
      thy2
      (*not by Sign.translations_global, which adds the rules where the polarity is negative*)
      |> not (null rules) ?
          Sign.map_syn (Syntax.update_trrules (Proof_Context.init_global thy) false rules))
  end;

fun reserved_notation key =
  error ("Notation " ^ quote (written key) ^ " is reserved and cannot be used for user constants");


(* caches *)

(*The caches of values computed from a theory (Theory_Cache): a value stays valid while the
  theory data that it is computed from are the same values (pointer_eq; 6.3.1, P1.1).  The data
  of the type layer that the tables read are written for a concept before its declaration here
  (declared), and for an instance before its name entry (nested_instance_defined), each of
  which makes a new value of Own_Entries.  The limits: of the values by concept, owner or key;
  of the values of a whole theory, all under the key "", whose stamps a lookup compares one by
  one.*)
val keyed_limit = 2048;
val whole_limit = 16;

structure Template_Cache = Theory_Cache(type dep = Templates.T val eq_dep = pointer_eq);

(*the constants on displaced symbols, plain and indexed*)
val displaced_constants =
  Template_Cache.make whole_limit Templates.get
    (fn _ => fn thy => fn _: string =>
      Symset.build (registry thy |> Symtab.fold (fn (_, {originals, indexed, ...}: registration) =>
        fold Symset.insert originals #> fold Symset.insert indexed)));


(* printing original constants (8.4, OS 2.8) *)

(*folding operations back into notation, when printing (6.8 P2): off for the candidates of a
  message, which types tell apart*)
val folding = Config.declare_bool ("concept_notation_folding", \<^here>) (K true);

(*each original constant with the symbols that it is on, by their keys and key names*)
val original_keys =
  Template_Cache.make whole_limit Templates.get
    (fn _ => fn thy => fn _: string =>
      Symtab.fold (fn (name, {template, originals, ...}: registration) =>
        fold (fn c => Symtab.cons_list (c, (#key template, name))) originals)
      (registry thy) Symtab.empty);

(*How an application of a constant is written.  An original constant takes the notation that
  Isabelle has for it in the current print modes: By_Symbol, with the key name, where that is the
  notation of a displaced symbol that the constant is on; By_Isabelle where it is another one, or
  where there is none and the constant prints by its name.*)
datatype original_notation = Not_Original | By_Isabelle | By_Symbol of string;

(*For c applied to n arguments: one lookup for each constant, and one query of the print tables
  for an original one.*)
fun original_notation ctxt =
  let
    val keys = original_keys (Proof_Context.theory_of ctxt) "";
    val format_of = Syntax.print_format (Proof_Context.syntax_of ctxt);
    fun slot (SOME d) = Delimiter d
      | slot NONE = Term_Slot;
  in
    fn c => fn n =>
      (case Symtab.lookup keys c of
        NONE => Not_Original
      | SOME symbols =>
          (case format_of (Lexicon.mark_const c) n of
            NONE => By_Isabelle
          | SOME format =>
              (case symbols_at (AList.lookup (op =) symbols) (map slot format) of
                [] => By_Isabelle
              | name :: _ => By_Symbol name)))
  end;

(*the symbol through which an original constant at type T prints where the uncheck leaves it as it
  is, notation as original_notation gives it: T mentions no concept type, so that no view stands
  next to the constant (8.5)*)
fun printed_symbol thy notation T =
  (case notation of
    By_Symbol name => if Concept_View_Step.raw_mentions thy T then NONE else SOME name
  | _ => NONE);

(*An original constant that the uncheck leaves and that prints by its name because of its type
  (8.4): one without a type, that is, text as parsed, for which no form was chosen; one whose
  type mentions a concept type (printed_symbol).  The print rules do not see it.  Where folding is
  off, original_ast_tr' prints every one by its name.*)
fun original_tr' c ctxt T args =
  if Config.get ctxt folding andalso
    (T = dummyT orelse Concept_View_Step.raw_mentions (Proof_Context.theory_of ctxt) T)
  then
    (case original_notation ctxt c (length args) of
      By_Symbol _ =>
        Term.list_comb (Const (Lexicon.mark_extern (Lexicon.mark_const c), T), args)
    | _ => raise Match)
  else raise Match;

(*An original constant prints through its symbol, in the implicit form, or by its name where
  folding is off.  A translation of the print AST, which comes after the print rules: they see the
  constant.*)
fun original_ast_tr' c ctxt args =
  (case original_notation ctxt c (length args) of
    By_Symbol name =>
      if Config.get ctxt folding then
        Ast.mk_appl (Ast.Constant name)
          (with_index (the_key (Proof_Context.theory_of ctxt) name)
            (Ast.Constant "_concept_noindex") args)
      else Ast.mk_appl (Ast.Constant (Lexicon.mark_extern (Lexicon.mark_const c))) args
  | _ => raise Match);

(*the print translations of the original constants cs, with one stamp, so that a merge keeps one*)
fun add_original_translations cs thy =
  let
    fun translations tr' =
      map (fn c => Syntax_Ext.stamp_trfun concept_stamp (Lexicon.mark_const c, tr' c)) cs;
  in
    thy |> Sign.map_syn (Syntax.update_trfuns (Proof_Context.init_global thy)
      ([], [], translations original_tr', translations original_ast_tr'))
  end;


(* obsolete usage: Isabelle's indexed syntax (2.11, 12.4) *)

(*a production of an annotation that writes \<index>*)
fun is_indexed xprod = String.isPrefix indexed_prefix (target xprod);

(*whether the annotation mx of x writes \<index>: its productions on the type with one argument
  for each "_" and for \<index> (Mixfix.default_constraint), so that no declared type decides*)
fun writes_index ctxt x mx =
  let val ctxt' = Context_Position.set_visible false ctxt in
    (case try (Mixfix.syn_ext_consts ctxt' []) [(x, Mixfix.default_constraint ctxt' mx, mx)] of
      SOME (Syntax_Ext.Syn_Ext {xprods, ...}) => exists is_indexed xprods
    | NONE => false)
  end;

(*a sentence of 12.4 on an obsolete usage: the error, else the warning; subject: without its
  article*)
fun obsolete_text is_error subject rest =
  (if is_error then "The " else "Obsolete usage: the ") ^ subject ^
    (if is_error then " must " else " should ") ^ rest;

(*\<index> in the annotation mx of x*)
fun index_annotation_text is_error x mx =
  obsolete_text is_error ("mixfix annotation of " ^ quote x ^ Position.here (Mixfix.pos_of mx))
    ("not contain " ^ quote "\<index>");

(*an argument of type index in the syntax declaration of c with the annotation mx*)
fun index_argument_text is_error c mx =
  obsolete_text is_error ("syntax declaration of " ^ quote c ^ Position.here (Mixfix.pos_of mx))
    ("not have an argument of type " ^ quote "index");


(* registration *)

(*Brings the grammar in line with the registry, which was old before, at the keys names: what they
  displace leaves (remove_displaced), a template that is new enters, and the original constants
  that are new get their print translations.  With the productions removed.*)
fun update_grammar (old: registration Symtab.table) names changed thy =
  let
    val regs = names |> map (fn name => (Symtab.lookup old name, the (registration thy name)));
    val templates =
      regs |> map_filter (fn (old_reg, {template, ...}: registration) =>
        if Option.map (fn {template = t, ...}: registration => t) old_reg = SOME template then NONE
        else SOME template);
    val originals =
      regs |> maps (fn (old_reg, {originals, ...}: registration) =>
        (case old_reg of
          SOME {originals = cs, ...} => subtract (op =) cs originals
        | NONE => originals))
      |> distinct (op =);
    val (removed, thy') = remove_displaced names changed thy;
  in
    (removed,
      thy'
      |> not (null templates) ? add_productions templates
      |> not (null originals) ? add_original_translations originals)
  end;

(*the template of the annotation mx of x at type T, which writes no \<index> (2.11): refused
  before Pure's checks on the declared type*)
fun annotated_template ctxt thy (x, T, mx) : template =
  let
    val _ =
      (case mx of
        NoSyn => raise Fail "annotated_template: no mixfix annotation"
      | _ => ());
    val _ = if writes_index ctxt x mx then error (index_annotation_text true x mx) else ();
    (*Pure's own checks and reports of the annotation as written, (structure) refused among them*)
    val Syntax_Ext.Syn_Ext {xprods, ...} =
      Mixfix.syn_ext_consts ctxt (Sign.logical_types thy) [(x, T, mx)];
  in production_template (List.last xprods) end;

(*the productions of the grammar with the key, without the symbol's own*)
fun other_productions key =
  let val name = key_name key in
    existing_productions (fn xprod => target xprod <> name andalso key_of_xprod xprod = key)
  end;

(*the registration of a key with the constants of the productions found of it in the grammar; none
  where no logical constant has the key and it is not registered*)
fun registration_with thy key found =
  (case (registration thy (key_name key), found) of
    (SOME reg, _) => SOME (fold_rev add_constant found reg)
  | (NONE, []) => NONE
  | (NONE, _) => SOME (shared_registration thy found));

(*the key gets the registration reg, with the constants of the productions found: these leave the
  grammar and stay in the record*)
fun register key found reg thy =
  let val name = key_name key in
    thy
    |> fold_rev (fn xprod => record_production (name, xprod)) found
    |> map_registry (Symtab.update (name, reg))
    |> update_grammar (registry thy) [name] [name] |> #2
  end;

(*Registers the template of an annotation for a package and gives the key name.  Where the key has
  a template in force already, that one stays, and the caller compares priorities.  Else the
  notation of logical constants with this key is displaced: their productions leave the
  grammar, ours take their priorities, and the constants are kept as the originals.*)
fun register_template ctxt {name, typ, mixfix = mx} thy =
  let
    val own = annotated_template ctxt thy (name, typ, mx);
    val key = #key own;
    val name' = key_name key;
    fun registered thy' =
      ({key = name', own = own, in_force = the (registration thy' name')}, thy');
  in
    if (case registration thy name' of SOME {asked, ...} => asked | NONE => false)
    then registered thy
    else
      let
        val (found, thy1) = other_productions key thy;
        val _ = if forall is_displaceable found then () else reserved_notation key;
        val {template, theory, owner, pos, originals, indexed, ...} =
          (case registration_with thy1 key found of
            SOME reg => reg
          | NONE =>
             {template = own, theory = Context.theory_long_name thy, owner = Of_Annotation,
              pos = Mixfix.pos_of mx, asked = true, originals = [], indexed = []});
        (*the displaced notation counts as registered first: its priorities stay, here in the layout
          of the annotation*)
        val template' =
          if is_template thy name' then template
          else
           {key = key, xsymbs = #xsymbs own, priorities = #priorities template,
            priority = #priority template};
        val reg =
         {template = template', theory = theory, owner = owner, pos = pos, asked = true,
          originals = originals, indexed = indexed};
      in registered (register key found reg thy1) end
  end;



(* theory merges (6.12 (1), (2)) *)

(*the annotation of a template, as messages and the list of notations quote it (2.7): an infix
  or a binder as such, else the template without its layout, without a list of priorities that are
  all 0 and without the priority 1000; index: the text of the index, "" where there is none;
  quote_with: cartouche or quote*)
fun annotation_with quote_with index ({key, xsymbs, priorities, priority}: template) =
  let
    val p = string_of_int priority;
    fun template () =
      quote_with (template_text index (without_layout xsymbs)) ^
      (if forall (fn q => q = 0) priorities then "" else " [" ^ commas (map string_of_int priorities) ^ "]") ^
      (if priority = 1000 then "" else " " ^ p);
  in
    (case (key, priorities) of
      ([Term_Slot, Delimiter d, Term_Slot], [p1, p2]) =>
        let val sy = quote_with (Syntax_Ext.escape d ^ index) in
          if p1 = priority andalso p2 = priority + 1 then "infixl " ^ sy ^ " " ^ p
          else if p1 = priority + 1 andalso p2 = priority then "infixr " ^ sy ^ " " ^ p
          else if p1 = priority + 1 andalso p2 = priority + 1 then "infix " ^ sy ^ " " ^ p
          else template ()
        end
    | ([Delimiter d, Binder_Slot, Delimiter ".", Term_Slot], [0, q]) =>
        "binder " ^ quote_with (Syntax_Ext.escape d ^ index) ^
          (if q = priority then "" else " [" ^ string_of_int q ^ "]") ^ " " ^ p
    | _ => template ())
  end;

val annotation = annotation_with cartouche "";

(*the form with the structure given as text, or without one*)
fun form_on (SOME s) = Explicit_Form s
  | form_on NONE = Implicit_Form;

(*the annotation of the template in force for a symbol key, with the index of the form right
  after its first delimiter; quote_with: cartouche or quote*)
fun key_annotation_with thy (form: string form) key quote_with =
  let val {key = k, xsymbs, priorities, priority} = #template (the (registration thy key)) in
    annotation_with quote_with (index_text form)
      {key = k, xsymbs = xsymbs |> form <> Implicit_Form ? insert_index, priorities = priorities,
       priority = priority}
  end;

(*with the given structure, or none*)
fun key_annotation thy key on = key_annotation_with thy (form_on on) key;

(*a production as its library or the declaration wrote it, for D16's variant and for D15: the
  template it amounts to, an index written "\<index>"*)
fun production_annotation (xprod as Syntax_Ext.XProd (_, xsymbs, _, _)) =
  annotation_with cartouche (if exists is_index_argument xsymbs then "\<index>" else "")
    {key = key_of_xprod xprod, xsymbs = xsymbs, priorities = argument_priorities xprod,
     priority = production_priority xprod};

fun same_registration (r1: registration, r2: registration) =
  #template r1 = #template r2 andalso eq_set (op =) (#originals r1, #originals r2);

(*the width of printed text as one sees it: each symbol is one column*)
fun width s = length (Symbol.explode (XML.content_of (YXML.parse_body s)));
fun pad n s = s ^ replicate_string (n - width s) " ";

(*the last line of these warnings; what: the symbol quoted, or "a symbol" for a table*)
fun precedence_line what =
  "Please use the attribute " ^ quote "notation_precedence" ^ " to give " ^ what ^
    " another precedence";

(*The warnings D15 and D16: the template in force for a symbol, and the incompatible
  annotations that are ignored.  A row: the symbol quoted, the template in force as the message
  shows it, the ignored annotation, whose it is ("of theory \"T\"", "of \"join\"", ...).  One
  sentence, or one table for several; then the line that names the attribute.*)
fun ignored_mixfix_text rows =
  (case distinct (op =) rows of
    [] => NONE
  | [(symbol, in_force, own, whose)] =>
      SOME (cat_lines
        ["The mixfix syntax of " ^ symbol ^ " is already specified as " ^ in_force ^
          ", and the incompatible specification " ^ quote own ^ " " ^ whose ^ " is ignored",
         precedence_line symbol])
  | rows' =>
      let
        val w1 = fold (Integer.max o width o #1) rows' 0;
        val w2 = fold (Integer.max o width o #2) rows' 0;
      in
        SOME (cat_lines
          ("The mixfix syntax of the following symbols is already specified, and the incompatible \
            \specifications are ignored:" ::
           map (fn (symbol, in_force, own, whose) =>
            "  " ^ pad w1 symbol ^ "    " ^ pad w2 in_force ^ "   ignored: " ^ own ^ " " ^ whose) rows'
           @ [precedence_line "a symbol"]))
      end);

(*D16, for the parents whose template of a key is not the one in force, with other priorities*)
fun merge_warning_rows (diffs: (string * registration * registration) list) =
  diffs |> filter (fn (_, r, merged) => not (same_precedence (#template r, #template merged)))
  |> map (fn (_, r, merged) =>
    (quote (written (#key (#template r))), annotation (#template merged), annotation (#template r),
      "of theory " ^ quote (#theory r)));

val merge_warning_text = ignored_mixfix_text o merge_warning_rows;

(*The theory that a warning at the beginning of thy names for a production: the first import that
  has it in its grammar.  Not in its record, which has also what that import displaces.*)
fun import_with thy xprod =
  let
    fun has parent = not (null (Syntax.get_xprods (fn x => x = xprod) (Sign.syntax_of parent)));
  in Context.theory_long_name (the_default thy (find_first has (Theory.parents_of thy))) end;

(*D16's variant, for a displaced production of a logical constant, plain or indexed, with
  priorities other than those of the template in force (2.7, indexed plan 3.3): the annotation as
  written, and the theory that origin gives for it, asked only for these*)
fun displaced_warning_rows origin (regs: (key * registration) list) removed =
  let
    val by_key =
      removed |> filter (is_some o target_const) |> map (`key_of_xprod) |> Key_Table.make_list;
  in
    regs |> maps (fn (key, {template, ...}: registration) =>
      Key_Table.lookup_list by_key key
      |> filter_out (fn xprod => same_precedence (production_template xprod, template))
      |> map (fn xprod =>
        (quote (written key), annotation template, production_annotation xprod,
         "of theory " ^ quote (origin xprod))))
  end;

fun displaced_warning_text thy regs removed =
  ignored_mixfix_text (displaced_warning_rows (import_with thy) regs removed);

(*a registration whose annotation is ignored, with other priorities than the template in force*)
fun ignored_registration
    (registered as {own, in_force, ...}: {key: string, own: template, in_force: registration}) =
  if same_precedence (own, #template in_force) then NONE else SOME registered;

(*D15, for declarations whose annotation is not the template in force: where the template in force
  was written, or the displaced constant it comes from*)
fun declaration_warning_row ({template, owner, pos, ...}: registration) own whose =
  (quote (written (#key template)),
   annotation template ^
    (case owner of
      Of_Constant c => " by " ^ quote (Long_Name.base_name c)
    | Of_Annotation => Position.here pos),
   own, whose);

fun declaration_warning_text items =
  items |> map (fn ({own, in_force, ...}: {key: string, own: template, in_force: registration}, whose) =>
    declaration_warning_row in_force (annotation own) whose)
  |> ignored_mixfix_text;


(*Puts the grammar of a theory in order, asking nothing about its parents (OS 5): the record, which
  rebuild reads off the grammar anew, gives every displaced symbol the constants that have a
  production of it, and with share displaces the symbols that constants share; what the
  registrations displace leaves the grammar.  differs: whether a parent does not have a
  registration as it is, so that it can bring what this theory displaces; changed: the keys of
  which a parent has another template (displacing).  With the rows of the warning for the
  annotations ignored, each with the theory that origin gives.*)
fun put_in_order {rebuild, share, differs} changed origin thy =
  let
    val old = registry thy;
    val thy1 = thy |> rebuild ? rebuild_record;
    val due =
      Symtab.fold_rev (fn (name, xprods) =>
        (case due_registration thy1 share (name, xprods) of
          SOME reg => cons (name, reg)
        | NONE => I)) (Recorded.get thy1) [];
    val thy2 = thy1 |> map_registry (fold Symtab.update due) |> Complete.put share;
    val regs = registry thy2;
  in
    if Symtab.is_empty regs orelse (not rebuild andalso not differs andalso null due)
    then ([], thy2)
    else
      let
        val (removed, thy3) = update_grammar old (Symtab.keys regs) changed thy2;
        val by_key = Symtab.dest regs |> map (fn (_, r) => (#key (#template r), r));
      in (displaced_warning_rows origin by_key removed, thy3) end
  end;

(*in the middle of a theory: with its own grammar alone*)
fun complete_theory thy =
  let
    val (rows, thy') = thy
      |> put_in_order {rebuild = true, share = true, differs = false} []
        (K (Context.theory_long_name thy));
    val _ = Option.app warning (ignored_mixfix_text rows);
  in thy' end;

(*At the beginning of a theory (2.7), after the merge of its imports: every production of the
  grammar whose key is registered and whose target is a logical constant outside the reserved set
  leaves it, wherever it came from.  A plain one's constant joins the original constants of the
  key, with its print translation (8.4), as registering does with the notation it finds; an
  indexed one is recorded.  Where a parent's registration of a key differs from the merged one,
  the productions of a template not in force leave too.  By the function that registering uses.
  Unless overloaded_syntax is off, a symbol that the constants of the merged record share is
  displaced (OS 2.5).  The record is read off the grammar where a parent's is not complete.  With
  one parent whose record is complete nothing is left to do.*)
fun tidy thy =
  let
    val name = Context.theory_long_name thy;
    val parents = Theory.parents_of thy;
    val rebuild = not (forall complete parents);
  in
    if Tidied.get thy = name orelse (length parents = 1 andalso not rebuild) then NONE
    else
      let
        val keys = registry thy;
        val parent_keys = parents |> map registry |> filter_out (fn pk => pointer_eq (pk, keys));
        val diffs =
          Symtab.dest keys |> maps (fn (key, merged) =>
            parent_keys |> map_filter (fn pk =>
              (case Symtab.lookup pk key of
                NONE => SOME NONE
              | SOME r => if same_registration (r, merged) then NONE else SOME (SOME r)))
            |> map (pair key) |> map (fn (k, r) => (k, r, merged)));
        val changed =
          diffs |> map_filter
            (fn (k, SOME r, m) => if #template r = #template m then NONE else SOME k | _ => NONE)
          |> distinct (op =);
        val share = Config.get_global thy overloaded_syntax;
        (*for what is displaced; the record stays incomplete without share*)
        val rebuild' = rebuild andalso (share orelse not (Symtab.is_empty keys));
        val (rows, thy') = thy
          |> put_in_order {rebuild = rebuild', share = share, differs = not (null diffs)} changed
            (import_with thy);
        val _ =
          ignored_mixfix_text
            (merge_warning_rows (map_filter (fn (k, SOME r, m) => SOME (k, r, m) | _ => NONE) diffs) @
             rows)
          |> Option.app warning;
      in SOME (Tidied.put name thy') end
  end;


(* declarations (OS 2.4, 2.6) *)

(*the registration that the record calls for, in the registry*)
fun settle name thy =
  (case due_registration thy true (name, recorded thy name) of
    SOME reg => map_registry (Symtab.update (name, reg)) thy
  | NONE => thy);

(*the production of a declaration in the record and the registry; the grammar follows when all
  declarations of a command are in*)
fun add_declared (key, xprod) thy =
  if is_some (section_infix key) then thy
  else
    let val name = key_name key
    in thy |> record_production (name, xprod) |> settle name end;

(*A removal takes the equal production from the record.  A constant without a production of a
  displaced symbol leaves the symbol; a symbol without a constant is displaced no more, unless a
  package asked for it.*)
fun remove_declared (key, xprod) thy =
  if is_some (section_infix key) then thy
  else
    let
      val name = key_name key;
      val thy' = Recorded.map (Symtab.remove_list (op =) (name, xprod)) thy;
      val stays = exists (fn x => target x = target xprod) (recorded thy' name);
      fun leave (reg as {asked, originals, indexed, ...}: registration) =
        if asked orelse not (null originals) orelse not (null indexed)
        then Symtab.update (name, reg) else Symtab.delete name;
    in
      (case registration thy' name of
        SOME reg =>
          if stays orelse not (has_constant reg xprod) then thy'
          else map_registry (leave (remove_constant xprod reg)) thy'
      | NONE => thy')
      |> settle name
    end;

(*the grammar after declarations at the keys names, where the registry was old before them: for the
  symbols that have a constant more, and for those displaced no more, whose own productions leave*)
fun follow_declarations old names thy =
  let
    fun more_constants name =
      (case (Symtab.lookup old name, registration thy name) of
        (_, NONE) => false
      | (NONE, SOME _) => true
      | (SOME (r: registration), SOME r') =>
          not (subset (op =) (#originals r', #originals r) andalso
            subset (op =) (#indexed r', #indexed r)));
    val displaced = filter more_constants names;
    fun is_freed name = Symtab.defined old name andalso not (is_template thy name);
    val freed = filter is_freed names;
  in
    thy
    |> not (null displaced) ? (update_grammar old displaced [] #> #2)
    |> not (null freed) ?
        (pass_over_grammar
          (Syntax.remove_xprods {keep_formats = K false} (member (op =) freed o target)) #> #2)
  end;

(*the warning D15 for the productions that declarations have added at the keys names, where the
  registry was old before; for a symbol displaced since then, for all its constants*)
fun warn_of_declarations old made names thy =
  names |> maps (fn name =>
    (case registration thy name of
      NONE => []
    | SOME (reg as {template, ...}) =>
        (if Symtab.defined old name
         then made |> filter (fn (key, _) => key_name key = name) |> map #2
         else rev (recorded thy name))
        |> filter (fn xprod =>
            has_constant reg xprod andalso
            not (same_precedence (production_template xprod, template)))
        |> map (fn xprod =>
            declaration_warning_row reg (production_annotation xprod)
              ("in the notation of " ^
                quote (Long_Name.base_name (the (target_const xprod)))))))
  |> ignored_mixfix_text |> Option.app warning;

(*The mode in which a declaration of this mode is left to Isabelle, by its production that the
  record looks at, if any.  That of a constant on the displaced symbol of its annotation affects
  printing only: what it says for reading is in the registry, and its formats say how Isabelle
  would print the constant (original_notation).  Nothing is left of an indexed one, as of a
  displaced indexed production (remove_displaced).*)
fun mode_left _ mode NONE = SOME mode
  | mode_left thy (mode as (name, _): Syntax.mode) (SOME (made as (_, xprod))) =
      if not (is_displaced thy made) then SOME mode
      else if is_indexed xprod then NONE
      else SOME (name, false);

(*The answer to Sign.Syntax_Declarations.  Of the declarations that add to the grammar, those of
  constants on displaced symbols are taken (mode_left).  Where overloaded_syntax is off, all is
  left to Isabelle, and the record is no longer complete.*)
fun syntax_declarations (ctxt, add) (thy, groups) =
  let
    fun changes_grammar ((_, input), decls) =
      input andalso exists (fn (_, _, mx) => not (Mixfix.is_empty mx)) decls;
  in
    if not (exists changes_grammar groups) then (thy, groups)
    else if not (Config.get_global thy overloaded_syntax) then
      (thy |> complete thy ? Complete.put false, groups)
    else
      let
        val thy1 = if complete thy then thy else complete_theory thy;
        val old = registry thy1;
        val hidden_ctxt = Context_Position.set_visible false ctxt;
        val groups' = groups |> map (fn (mode as (_, input), decls) =>
          (mode, decls |> map (fn decl =>
            (if input then declared_production hidden_ctxt thy1 decl else NONE, decl))));
        val made = maps (map_filter #1 o #2) groups';
        val names =
          made |> map #1 |> filter_out (is_some o section_infix) |> map key_name |> distinct (op =);
        val thy2 = fold (if add then add_declared else remove_declared) made thy1;
        val _ = warn_of_declarations old (if add then made else []) names thy2;
        val thy3 = follow_declarations old names thy2;
        fun left (mode, decls) =
          decls |> map_filter (fn (made, decl) =>
            (case mode_left thy3 mode made of
              SOME mode' => SOME (mode', decl)
            | NONE =>
                (*it reports its annotation as Isabelle does for the others*)
                (Mixfix.syn_ext_consts ctxt (Sign.logical_types thy3) [decl]; NONE)));
      in (thy3, if add then AList.coalesce (op =) (maps left groups') else groups) end
  end;

(*The answer to Local_Syntax.Const_Declarations, whatever overloaded_syntax says: the stored
  notation of a constant on the displaced symbol of its annotation adds nothing to the grammar
  of a context (mode_left).  It is asked at every build of one: the annotation is read only for
  the constants on displaced symbols.*)
fun local_declarations (thy, add) groups =
  if not add then groups
  else
    let
      val consts = displaced_constants thy "";
      val ctxt =
        Lazy.lazy (fn () => Context_Position.set_visible false (Proof_Context.init_global thy));
      fun left (mode as (_, input)) (decl as (c, _, _)) =
        (if input andalso Symset.member consts (Lexicon.unmark_const c)
         then declared_production (Lazy.force ctxt) thy decl else NONE)
        |> mode_left thy mode |> Option.map (rpair decl);
    in
      groups |> maps (fn (mode, decls) => map_filter (left mode) decls) |> AList.coalesce (op =)
    end;


(* the attribute notation_precedence (OS 2.3) *)

(*the production in force of the symbol of the annotation mx becomes that of mx; a symbol that is
  not displaced is displaced by it*)
fun set_precedence mx thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val template =
      annotated_template ctxt thy ("notation_precedence", Mixfix.default_constraint ctxt mx, mx);
    val key = #key template;
    val pos = Mixfix.pos_of mx;
    val quoted = quote (written key) ^ Position.here pos;
    val (found, thy1) = other_productions key thy;
    val _ =
      if forall is_displaceable found then ()
      else
        error ("The precedence of the notation " ^ quoted ^
          " cannot be set: the notation is reserved");
  in
    (case registration_with thy1 key found of
      SOME {asked, originals, indexed, ...} =>
        register key found
          {template = template, theory = Context.theory_long_name thy, owner = Of_Annotation,
           pos = pos, asked = asked, originals = originals, indexed = indexed} thy1
    | NONE => error ("The notation " ^ quoted ^ " is not declared for any constant"))
  end;

(*an infix annotation without its parentheses, or any annotation as a declaration has it*)
val precedence_annotation =
  let
    fun infix_ (keyword, make) =
      Parse.$$$ keyword |-- Parse.!!! (Parse.input (Parse.string || Parse.cartouche) -- Parse.nat)
      >> (fn (sy, p) => fn range => make (sy, p, range));
  in
    Scan.trace (infix_ ("infixl", Infixl) || infix_ ("infixr", Infixr) || infix_ ("infix", Infix))
      >> (fn (mx, toks) => mx (Token.range_of toks)) ||
    Parse.mixfix
  end;

val notation_precedence: attribute context_parser =
  Scan.lift precedence_annotation >> (fn mx =>
    Thm.declaration_attribute (fn _ => Context.mapping (set_precedence mx) I));



(** names **)

(*the short names that are keys: components, definitions of blocks, qualifiers of views, names
  of instances*)
structure Name_Keys = Theory_Data
(
  type T = Symset.T;
  val empty = Symset.empty;
  val merge = Symset.merge;
);

val is_name_key = Symset.member o Name_Keys.get;
val add_name_key = Name_Keys.map o Symset.insert;

(*whether reading takes a bare identifier as a trigger here: an unqualified short name that is a
  key and no fixed variable*)
fun bare_trigger ctxt a =
  is_name_key (Proof_Context.theory_of ctxt) a andalso not (Long_Name.is_qualified a) andalso
  is_none (Variable.lookup_fixed ctxt a);

(*Isabelle's reading of the name as a constant is asked for only where the trigger is resolved;
  where Isabelle reads it as a free variable, the trigger carries that variable (2.2), so that
  what looks at the free variables between parse and check sees those it sees without concepts*)
fun decode_free (ctxt, (a, _: Position.T list)) (t: term) =
  if bare_trigger ctxt a then
    raise Syntax_Phases.Decode_Free.Success
      (trigger a
        (case Proof_Context.lookup_free ctxt a of
          SOME x => Bound 0 $ Free (x, fastype_of t)
        | NONE => Bound 0))
  else t;

(*a name with a written structure: the identifier before the structure is always read as a
  key, and an identifier that is none fails here, which keeps the reading unique where the
  grammar of another library overlaps*)
fun name_index_tr ctxt [x, r] =
      let
        val (a, pos) =
          (case x of
            Const ("_constrain", _) $ Free (a, _) $ pos => (a, SOME pos)
          | Free (a, _) => (a, NONE)
          | _ => raise TERM ("_concept_name_index", [x, r]));
        val here =
          (case Option.mapPartial Term_Position.decode_position1 pos of
            SOME {pos, ...} => Position.here pos
          | NONE => "");
      in
        if is_name_key (Proof_Context.theory_of ctxt) a then
          (case pos of
            SOME pos => parsed_trigger a r pos
          | NONE => Const (Lexicon.mark_const trigger_head, dummyT) $ payload a dummyT r)
        else
          error ("The name " ^ quote a ^ here ^ " cannot be written with a structure " ^
            quote (Syntax.string_of_term ctxt (Term_Position.strip_positions r)) ^
            ": no concept has a component, definition or instance named " ^ quote a)
      end
  | name_index_tr _ ts = raise TERM ("_concept_name_index", ts);



(** the entries of a concept **)

(*the key as a message quotes it, with the form given as text*)
fun written_key_with thy (form: string form) key =
  if is_symbol_key key then written_with form (the_key thy key) else key ^ index_text form;

fun written_key thy = written_key_with thy Implicit_Form;

(*a symbol or a name as it is written on the structure given as text, or without one:
  \<otimes>\<^bsub>G\<^esub>, carrier\<^bsub>G\<^esub>*)
fun key_text thy key on = written_key_with thy (form_on on) key;

(*the structure that the entries of a concept speak of*)
fun structure_of thy name = Free ("\<S>", #scheme (Concept_Type.the_info thy name));

(*An entry that a concept declares itself: a component, the qualifier of a view, a definition
  of its block, a notation, the name of an instance of its body.  The term is over \<S> at the
  declared type arguments.  id: the theory that wrote it and its build position, which orders the
  entries of a concept in its table (6.8 P2).*)
type id = {theory: string, build: int};
type own = {key: string, term: term, id: id};

fun next_build (ids: id list) = fold (Integer.max o #build) ids ~1 + 1;

(*schematic type variables renamed in order of occurrence, from 'a on, apart from the type
  frees*)
fun canonical_renaming vars frees =
  TVars.make (map2 (fn v => fn a => (v, TVar ((a, 0), #2 v))) vars
    (Name.invent (Name.make_context (map #1 frees)) Name.aT (length vars)));
fun canonical_tvars T =
  Term_Subst.instantiateT (canonical_renaming (rev (Term.add_tvarsT T [])) (Term.add_tfreesT T [])) T;

(*one key: the same name; for a symbol also the same type pattern, but for the names of its
  schematic type variables*)
fun key_of (key, T) = (key, if is_symbol_key key then SOME (canonical_tvars T) else NONE);

(*tables of entries by name, then by key, each key with its versions (Superseding); the first
  value stays where the second adds nothing, so that the caches keep their values*)
fun merge_versions tabs = Symtab.join (fn _ => fn (xs, ys) =>
  if pointer_eq (xs, ys) then raise Symtab.SAME
  else
    let
      fun add (key, v2) zs =
        (case AList.lookup (op =) zs key of
          NONE => (key, v2) :: zs
        | SOME v1 =>
            let val v = Superseding.merge (v1, v2)
            in if pointer_eq (v, v1) then zs else AList.update (op =) (key, v) zs end);
      val zs = fold_rev add ys xs;
    in if pointer_eq (zs, xs) then raise Symtab.SAME else zs end) tabs;
fun declare_version thy (name, key) entry =
  Symtab.map_default (name, [])
    (AList.map_default (op =) (key, Superseding.empty) (#2 o Superseding.declare thy entry));

(*the declarations of each concept, by key (Superseding): a later one on a key supersedes*)
structure Own_Entries = Theory_Data
(
  type T = ((string * typ option) * own Superseding.versions) list Symtab.table;
  val empty = Symtab.empty;
  val merge = merge_versions;
);

structure Own_Cache = Theory_Cache(type dep = Own_Entries.T val eq_dep = pointer_eq);

(*the entries of a concept that count*)
fun own_entries thy name =
  these (Symtab.lookup (Own_Entries.get thy) name) |> maps (Superseding.counting o #2);

(*the normal form of the term of an entry (3.1): rewritten by the equations of the views in it
  that need no context, Concept_Type.concept_equation_conv, then beta-eta contracted*)
fun normal_term thy t =
  Envir.beta_eta_contract
    (if Concept_Type.has_concept_equation_redex thy t then
      Thm.term_of (Thm.rhs_of
        (Concept_Type.concept_equation_conv (Proof_Context.init_global thy)
          (Thm.global_cterm_of thy t)))
    else t);

(*an entry as it is stored: its type variables other than the concept's are schematic*)
fun normal_entry thy concept term =
  let val args = map #1 (#args (Concept_Type.the_info thy concept)) in
    normal_term thy term
    |> Term.map_types (Term.map_atyps (fn T as TFree (a, S) =>
        if member (op =) args a then T else TVar ((a, 0), S) | T => T))
  end;

(*the newest entry of a concept counts, so the next build position is one above those that count*)
fun declare_own {concept, key, term} thy =
  let
    val term' = normal_entry thy concept term;
    val build = next_build (map #id (own_entries thy concept));
    fun entry (theory, _) : own = {key = key, term = term', id = {theory = theory, build = build}};
  in
    thy
    |> Own_Entries.map (declare_version thy (concept, key_of (key, fastype_of term')) entry)
    |> not (is_symbol_key key) ? add_name_key key
  end;

(*a symbol for an operation of the concept: its template, and the entry under its key*)
fun declare_notation {concept, name, term, mixfix} thy =
  let
    val ({key, ...}, thy') =
      register_template (Proof_Context.init_global thy)
        {name = name, typ = fastype_of term, mixfix = mixfix} thy;
  in declare_own {concept = concept, key = key, term = term} thy' end;



(** static notation tables **)

(*where an entry of a table comes from: the concept itself, its major parent, a view, an
  assumption of its header that says the structure under views of major parents (an edge), one
  that says another structure*)
datatype category = Own | Major | View of string | Edge | Assumption;

(*concept: the one that declares the entry; pattern: the type of the term*)
type entry =
 {key: string, term: term, pattern: typ, category: category, concept: string, id: id option};

fun entry_key ({key, pattern, ...}: entry) = (key, pattern);

(*the entries of the table of a concept, at type arguments Ts, with u for \<S>*)
fun compose thy (Ts, name) u category (entries: entry list) =
  let
    val args = #args (Concept_Type.the_info thy name);
    val inst = Term.typ_subst_atomic (map2 (fn arg => fn T => (TFree arg, T)) args Ts);
    val S = Term.map_types inst (structure_of thy name);
  in
    entries |> map (fn {key, term, pattern, concept, id, ...} =>
      {key = key, term = normal_term thy (Term.subst_free [(S, u)] (Term.map_types inst term)),
       pattern = inst pattern, category = category, concept = concept, id = id})
  end;

(*an entry whose key is none of keys, each a name with a pattern*)
fun lacking_key keys =
  let val keys' = map key_of keys
  in fn entry => not (member (op =) keys' (key_of (entry_key entry))) end;

(*an entry whose key none of entries has*)
fun lacking (entries: entry list) = lacking_key (map entry_key entries);

fun owner_of thy name = #owner (Concept_Type.the_info thy name);

(*a proposition that says as a whole a concept D of a structure u without schematic variables:
  D and u*)
fun structure_fact thy prop =
  (case Concept_Package.dest_fact thy prop of
    SOME (d, _, u) =>
      if is_some (Concept_Type.get_info thy d) andalso not (Term.exists_subterm is_Var u)
      then SOME (d, u) else NONE
  | NONE => NONE);

(*structure_fact of a proposition with its outer !! opened into schematic variables, as the
  rule of a component has it (Concept_Package, local_form)*)
fun opened_structure_fact thy prop =
  structure_fact thy
    (Term.subst_bounds
      (rev (map (fn (x, T) => Var ((x, 0), T)) (Term.strip_all_vars prop)),
       Term.strip_all_body prop));

(*The assumptions of the header of a concept that say another structure (6.3.2 class 4), in
  their order: each whose stated proposition is a concept fact D u as a whole, with D and u over
  \<S>.  A component's rule is C ?S ==> the proposition, its outer !! opened: one under ==>, an
  equation or a conjunction of the meta-logic is no concept fact (dest_fact); one under !!
  leaves a schematic variable in u*)
fun other_structure_facts thy name =
  (case Concept_Package.get_concept thy name of
    NONE => []
  | SOME {components, ...} =>
      components |> map_filter (fn {kind = Concept_Package.Plain, rule, ...} =>
          let
            val (premise, prop) = Logic.dest_implies (Thm.prop_of rule);
            val (_, _, v) = the (Concept_Package.dest_fact thy premise);
            val env = Pattern.match thy (v, structure_of thy name) (Vartab.empty, Vartab.empty);
          in opened_structure_fact thy (Envir.subst_term env prop) end
        | _ => NONE));

(*the class of a proposition of a header in the table of its concept
  (CONCEPT_DESIGN_D_NOTATION.md 6): class 2 by its parent edge, class 4 by its concept and its
  structure term over \<S>*)
datatype assumption_class = Class2 of string * string list | Class4 of string * term;

fun same_class (Class2 e1, Class2 e2) = e1 = e2
  | same_class (Class4 (C1, K1), Class4 (C2, K2)) = C1 = C2 andalso K1 aconv K2
  | same_class _ = false;

(*the class of a proposition over the structure S of the header of a concept as the stored
  concept has it: class 2 by the parent edge that define reads from it, else class 4 as
  other_structure_facts reads its rule*)
fun stored_class thy S prop =
  (case Concept_Package.dest_edge thy S prop of
    SOME edge => SOME (Class2 edge)
  | NONE => Option.map Class4 (opened_structure_fact thy prop));

(*What the table of a concept is built from, given as arguments, so that a header being read
  builds it before the concept is stored.  own: its own entries (design D 3.2 class 5); above:
  the concept owning the type of the structure of its major parent; sources: its major parent
  and the edges of its header, each a concept that holds of the structure under views of major
  parents, by their constants, the one applied first at the head, none for the structure itself,
  with inst, the types of its type parameters, and level, whether its structure has the type of
  the structure of the major parent; views: each view with a qualifier, its name, its term over
  \<S> and its parent; others: the assumptions of its header that say another structure, each its
  concept and its structure term over \<S>*)
type parts =
 {name: string, own: own list, above: string option,
  sources: {concept: string, views: string list, inst: (typ * typ) list, level: bool} list,
  views: (string * term * Concept_Type.parent) list,
  others: (string * term) list};

(*above and sources of the parts of a concept with the given parent edges, as
  Concept_Package.parent_edges has them: also before the concept is stored*)
fun part_with thy name edges =
  let
    val {parent, ...} = Concept_Type.the_info thy name;
    val S = structure_of thy name;
    val major_type = Option.map (Concept_Type.value_type thy) parent;
    fun source (D, views) =
      let val T = fastype_of (Concept_Type.apply_views thy views S) in
        {concept = D, views = views, inst = Concept_Type.parameters_at thy D T,
         level = (major_type = SOME T)}
      end;
  in
    {above = Option.map (fn (_, P) => #owner (Concept_Type.the_info thy P)) parent,
     sources = map source edges}
  end;

fun part_of thy name = part_with thy name (Concept_Package.parent_edges thy name);

(*What a concept gets from its sources, at its type arguments, before its own entries displace
  any (6.3.2, 6.3.3).  The sources that say \<S>, its major parent and the edges of its header
  (part_with), come in no order between them: two terms on a key stay, a conflict reported where
  the key is read; where the owner of the type of the major parent's structure has a key name, a
  source on another type brings nothing on it.
  Then on keys that are not there yet, the first coming first: the symbols of each view, from
  left to right; of each other assumption of the header, in its order.*)
fun inherited_of table thy ({name, above, sources, views, others, ...}: parts)
    : entry list =
  let
    val {parent, ...} = Concept_Type.the_info thy name;
    val S = structure_of thy name;
    val blocked = (case above of SOME O => map #key (table thy O) | NONE => []);
    val parents =
      sources |> maps (fn {concept = d, views = vs, inst, level} =>
        compose thy (map #2 inst, d) (Concept_Type.apply_views thy vs S)
          (if SOME d = Option.map #2 parent then Major else Edge) (table thy d)
        |> not level ? filter_out (member (op =) blocked o #key));
    fun add more entries = entries @ filter (lacking entries) (filter (is_symbol_key o #key) more);
    fun add_view (view, u, p as (_, view_concept)) =
      add (compose thy p u (View view) (table thy view_concept));
    fun add_assumption (d, u) =
      add (compose thy (Concept_Type.parent_at thy d u) u Assumption (table thy d));
  in
    parents
    |> fold add_view views
    |> fold add_assumption others
  end;

(*the views of a concept with a qualifier, as parts have them*)
fun qualified_views thy name =
  let val S = structure_of thy name in
    #views (Concept_Type.the_info thy name) |> map_filter
      (fn {name = view, qualifier = SOME _, parent, ...} =>
          SOME (view, Concept_Type.apply_views thy [view] S, parent)
        | _ => NONE)
  end;

(*the parts of a concept that is declared, from the data of the theory*)
fun stored_parts thy name : parts =
  let val {above, sources} = part_of thy name in
    {name = name, own = own_entries thy name, above = above, sources = sources,
     views = qualified_views thy name, others = other_structure_facts thy name}
  end;

(*The table of a concept from its parts, in the order of 6.8 P2.  Its own entries come first, by
  build position from the largest, the same position by theory, and displace what it gets on the
  same key; an entry that comes twice is kept once.*)
fun build_table table thy (parts: parts) : entry list =
  let
    val own =
      #own parts
      |> sort (fn ({id = a, ...}: own, {id = b, ...}: own) =>
          prod_ord (rev_order o int_ord) string_ord ((#build a, #theory a), (#build b, #theory b)))
      |> map (fn {id, key, term} =>
        {key = key, term = term, pattern = fastype_of term, category = Own, concept = #name parts,
         id = SOME id});
  in
    own @ filter (lacking own) (inherited_of table thy parts)
    |> distinct (fn (e1, e2) => #key e1 = #key e2 andalso #term e1 aconv #term e2)
  end;

(*the table of a concept that is declared; empty for a concept that has no place in the data
  yet: one being declared, before its declaration here (declared)*)
fun compute_table table thy name : entry list =
  if not (Symtab.defined (Own_Entries.get thy) name) then []
  else build_table table thy (stored_parts thy name);

val table = Own_Cache.make keyed_limit Own_Entries.get compute_table;
fun inherited thy name = inherited_of table thy (stored_parts thy name);


(* the header being read *)

(*A row of the printing table (P1.1, P1.2): the pattern of an operation, its key, and the
  structure of the pattern if it has one.  slots: the pattern's variables for the arguments, in
  order.  concepts: those of whose tables the row is an entry, each with the entry's place there,
  the most general first (P1.1); none for an original constant and for an entry of an instance.*)
type row =
 {pattern: term, key: string, slots: term list, structure_var: term option,
  concepts: (string * int) list};

(*What a header is reading, for its texts (CONCEPT_DESIGN_D_NOTATION.md 12.2, 12.3): the right side
  of a where; an assumption; an assumption of class 4 checked alone (6.3.2), or one with a trigger
  at its head: as written, with its first position (first_pos), and the concept facts of the
  candidates of class 4 written after it, as far as they are known at its turn: C K as
  header_class gives it, and C e for those with a trigger e at the head whose candidates give one
  C (6, H1.2), read only for an error.*)
datatype header_statement =
  Where_Right_Side |
  Header_Assumption |
  Alone_Check of {fact: term, pos: Position.T, later: (string * term) list lazy};

(*The header of the concept being read, which is not stored yet (CONCEPT_DESIGN_D_NOTATION.md 6):
  the concept, the part of its table that the statement being read sees, the printing table's
  rows with that table, what the statement is, and the class that each proposition of the
  header was read as, in its order, once all are read (header_reading), else none.  Set only by
  put_header.*)
type reading_header =
 {concept: string, table: entry list, rows: row list Symtab.table lazy,
  statement: header_statement, classes: assumption_class option list};

structure Reading_Header = Proof_Data
(
  type T = reading_header option;
  fun init _ = NONE;
);

(*the table of the concept c, the concept X having the table tbl*)
fun table_with thy (X, tbl) c = if c = X then tbl else table thy c;

(*the table of the concept c here: in a header being read, that of its concept is the part of
  the table it sees*)
fun table_in ctxt c =
  (case Reading_Header.get ctxt of
    SOME {concept, table = tbl, ...} => table_with (Proof_Context.theory_of ctxt) (concept, tbl) c
  | NONE => table (Proof_Context.theory_of ctxt) c);

fun provides ctxt c key = exists (fn {key = k, ...}: entry => k = key) (table_in ctxt c);


(* the tables of instances (6.3.5) *)

(*An entry of the table of an instance: the instance term and what the key reads as on it, in
  the normal form (3.1), both over the parameters of the instance as schematic variables
  (foo |-> group.sub.foo ?S ?H on group.sub ?S ?H)*)
type instance_entry = {key: string, instance_term: term, term: term};

(*the tables of instances by key name, then by instance and key (Superseding): a later binding of
  a key in the context of an instance supersedes (3.8)*)
structure Instance_Entries = Theory_Data
(
  type T = ((string * (string * typ option)) * instance_entry Superseding.versions) list Symtab.table;
  val empty = Symtab.empty;
  val merge = merge_versions;
);

(*the parameters of an instance term, and its type variables, made schematic*)
fun over_parameters instance_term =
  let val vars = map (fn (x, T) => (Free (x, T), Var ((x, 0), T))) (Term.add_frees instance_term [])
  in Term.subst_free vars #> Term.map_types Logic.varifyT_global end;

fun add_instance_entry instance {key, instance_term, term} thy =
  let
    val gen = over_parameters instance_term;
    val entry = {key = key, instance_term = gen instance_term, term = gen (normal_term thy term)};
  in
    thy
    |> Instance_Entries.map (declare_version thy (key, (instance, key_of (key, fastype_of (#term entry)))) (K entry))
    |> not (is_symbol_key key) ? add_name_key key
  end;

(*the entries with the key that count, with the name of the instance*)
fun instances_with_key thy key =
  these (Symtab.lookup (Instance_Entries.get thy) key)
  |> maps (fn ((instance, _), versions) => map (pair instance) (Superseding.counting versions));

(*The entries with the key of the tables of instances whose instance term the structure K is,
  at some parameters; typed; with the name of the instance.  For each key at K (a symbol's at
  each pattern), of the tables on the lookup chain of the context, which only that of an
  instance context has, the first with the key wins, the terms not compared; elsewhere each
  table counts (3.5)*)
fun instance_entries ctxt key K =
  let
    val thy = Proof_Context.theory_of ctxt;
    val apart = Logic.incr_indexes ([], Term.maxidx_of_term K + 1);
    val found =
      instances_with_key thy key |> map_filter (fn (instance, {instance_term, term, ...}) =>
        try (Pattern.match thy (apart instance_term, K)) (Vartab.empty, Vartab.empty)
        |> Option.map (fn env => (Envir.subst_term env (apart term), instance)));
    val chain = Proof_Context.default_fact_qualifiers ctxt;
    fun on_chain (_, instance) =
      let val i = find_index (member (op =) (Concept_Package.recorded_prefixes thy instance)) chain
      in if i < 0 then NONE else SOME (i, instance) end;
    fun first_on_chain group =
      (case sort (int_ord o apply2 #1) (map_filter on_chain group) of
        (_, first) :: _ => filter (fn (_, instance) => instance = first) group
      | [] => group);
  in
    found
    |> partition_eq (op = o apply2 (fn (t, _) => key_of (key, fastype_of t)))
    |> maps first_on_chain
    |> distinct (op aconv o apply2 #1)
  end;



(** the sources at a position **)

(* structures and the concepts on them *)

(*a pre-term without the position constraints around it: parameters in a check, position types
  in a parsed term as a stored bracket has it*)
fun is_position (Const ("_type_constraint_", Type ("fun", [T, _]))) =
      Type_Infer.is_paramT T orelse Term_Position.detect_positionT T
  | is_position _ = false;

fun strip_position (t as c $ u) = if is_position c then strip_position u else t
  | strip_position t = t;

(*a pre-term without the type constraints around it*)
fun unconstrained (Const ("_type_constraint_", _) $ u) = unconstrained u
  | unconstrained u = u;

(*parsed terms as a check prepares them before its stages: their sorts, then their positions as
  inference parameters*)
fun prepare_parsed ctxt =
  #2 o Proof_Context.prepare_sorts ctxt #> #1 o Type_Infer_Context.prepare_positions ctxt;

(* types *)

(*U with its schematic type variables apart from those of T*)
fun apart T U = Logic.incr_tvar (Term.maxidx_of_typ T + 1) U;

(*T is an instance of U; T is strictly more specific*)
val instance = Sign.typ_instance;
fun strict_instance thy (T, U) = instance thy (T, U) andalso not (instance thy (U, T));

(*T with every type variable schematic: its type frees at an index above its schematic ones*)
fun all_schematic T =
  let val k = Term.maxidx_of_typ T + 1
  in Term.map_atyps (fn TFree (a, S) => TVar ((a, k), S) | U => U) T end;

(*T and U have a common instance, sorts included*)
fun unifier thy (T, U) =
  let val U' = apart T U
  in try (Sign.typ_unify thy (T, U')) (Vartab.empty, Int.max (Term.maxidx_of_typ T, Term.maxidx_of_typ U')) end;

(*T, apart from the type U of a structure, unified with U; matched where U is an instance, so
  that the structure keeps its own type variables, as printing needs; maxidx: the greatest index
  of both*)
fun structure_unifier thy (T, U) maxidx =
  (Sign.typ_match thy (T, U) Vartab.empty, maxidx)
    handle Type.TYPE_MATCH => Sign.typ_unify thy (T, U) (Vartab.empty, maxidx);

(*the term obj is the term pat at an instance of its types*)
fun term_instance thy (obj, pat) =
  let
    fun mtch (Const (a, T), Const (b, U)) = if a = b then Sign.typ_match thy (U, T) else raise Type.TYPE_MATCH
      | mtch (Free (a, T), Free (b, U)) = if a = b then Sign.typ_match thy (U, T) else raise Type.TYPE_MATCH
      | mtch (Var (a, T), Var (b, U)) = if a = b then Sign.typ_match thy (U, T) else raise Type.TYPE_MATCH
      | mtch (Bound i, Bound j) = if i = j then I else raise Type.TYPE_MATCH
      | mtch (Abs (_, T, t), Abs (_, U, u)) = Sign.typ_match thy (U, T) #> mtch (t, u)
      | mtch (t1 $ t2, u1 $ u2) = mtch (t1, u1) #> mtch (t2, u2)
      | mtch _ = raise Type.TYPE_MATCH;
  in can (fn () => mtch (obj, pat) Vartab.empty) () end;

(*the entries of the concept c with the key, on a structure K: the concept's type arguments,
  apart from every type variable of K, unified with the type of K (structure_unifier), \<S> the
  term K at the unified type (the type of K has schematic variables where K has copies, R6.2);
  with each the instantiation of the types of K, under which K occurs in the entry*)
fun entries_on ctxt c key K =
  let
    val thy = Proof_Context.theory_of ctxt;
    val k = Term.maxidx_of_term K + 1;
    val params = Term.map_atyps (fn TFree (a, S) => TVar ((a, k), S) | U => U);
    val scheme = params (#scheme (Concept_Type.the_info thy c));
    val (tyenv, maxidx) = structure_unifier thy (scheme, fastype_of K) k;
    val inst = Envir.norm_type tyenv;
    val S = Term.map_types (params #> inst) (structure_of thy c);
    val K' = Term.map_types inst K;
  in
    table_in ctxt c |> filter (fn e => #key e = key) |> map (fn e =>
      let
        (*the entry's own schematic type variables stay apart from the concept's*)
        val term = Term.map_types (Logic.incr_tvar (maxidx + 1) #> params #> inst) (#term e);
      in (Term.subst_free [(S, K')] term, e, inst) end)
  end
  handle Type.TUNIFY => [];

(*the two indices (6.13): the concepts of an owner; the concepts whose tables have a key*)
val concepts_of_owner =
  Own_Cache.make keyed_limit Own_Entries.get (fn _ => fn thy => fn owner =>
    Symtab.keys (Own_Entries.get thy) |> filter (fn c => owner_of thy c = owner));
val concepts_with_key =
  Own_Cache.make keyed_limit Own_Entries.get (fn _ => fn thy => fn key =>
    Symtab.keys (Own_Entries.get thy) |> filter (fn c => exists (fn e => #key e = key) (table thy c)));

(*the concepts on a type: its owner, and the concepts without leaves of their own whose type
  has a common instance with it (a refinement on an instance of the owner's type, R2.3)*)
fun concepts_on thy T =
  (case Concept_Type.owner_of_type thy T of
    NONE => []
  | SOME (owner, _) =>
      owner :: (concepts_of_owner thy owner |> filter (fn c =>
        c <> owner andalso
        is_some (unifier thy (T, Logic.varifyT_global (#scheme (Concept_Type.the_info thy c)))))));

(*the term u of a key clashes with its term t on the same structure: the terms differ and, for a
  symbol, their types unify (6.16 item 3, an instance context)*)
fun clashes thy symbol t u =
  (not symbol orelse is_some (unifier thy (fastype_of t, fastype_of u))) andalso
  not (Term.aconv_untyped (t, u));

(*the own entry u of a concept rebinds the entry t that it gets (6.16 invariant 1), both on the
  concept's structure: the terms differ and, for a symbol, some types for the concept's
  parameters (the type frees of both) make the type of u an instance of that of t.  The
  schematic variables of t, its own, may be instantiated; those of u stay fixed, and no parameter
  takes a type that contains one of them.*)
fun rebinds thy symbol t u =
  not (Term.aconv_untyped (t, u)) andalso
  (not symbol orelse
    let
      val (T, U) = (fastype_of t, fastype_of u);
      val k = Int.max (Term.maxidx_of_typ T, Term.maxidx_of_typ U) + 1;
      val params = Term.add_tfreesT T (Term.add_tfreesT U []);
      fun param (a, S) = TVar ((a, k), S);
      val own = map #1 (Term.add_tvarsT U []);
      val fixed = own ~~ Name.variant_list (map #1 params) (map #1 own);
      val T' = Term.map_atyps (fn TFree x => param x | V => V) T;
      val U' =
        Term.map_atyps (fn TFree x => param x
          | TVar (xi, S) => TFree (the (AList.lookup (op =) fixed xi), S) | V => V) U;
      fun takes_own V = exists (fn (a, _) => member (op =) (map #2 fixed) a) (Term.add_tfreesT V []);
    in
      (case try (Sign.typ_unify thy (T', U')) (Vartab.empty, k) of
        SOME (env, _) => not (exists (takes_own o Envir.norm_type env o param) params)
      | NONE => false)
    end);

(*R1: the entries with the key of the concepts cs on the structure K: the owner's where it is
  among cs and has the key, with the entries that another of cs declared itself and that rebind
  one of the owner's as that concept gets it (after a merge, 6.3.9); else those of all of cs.
  With the concept of each and its entry.  By type (6.3.9, R2), cs are the concepts on the type
  of K, its owner first.*)
fun concept_entries ctxt key cs K =
  let
    val thy = Proof_Context.theory_of ctxt;
    val owner_has =
      (case cs of
        c :: _ =>
          let val O = owner_of thy c in
            if member (op =) cs O then map (fn (t, e, inst) => (t, O, e, inst)) (entries_on ctxt O key K)
            else []
          end
      | [] => []);
    fun clashing O c =
      let
        val (_, Ts) = the (Concept_Type.owner_of_type thy (#scheme (Concept_Type.the_info thy c)));
        val owners =
          table_in ctxt O |> filter (fn e => #key e = key)
          |> compose thy (Ts, O) (structure_of thy c) Major |> map #term;
      in
        entries_on ctxt c key K |> filter (fn (_, e, _) =>
          #category e = Own andalso #concept e = c andalso
          exists (fn t => rebinds thy (is_symbol_key key) t (#term e)) owners)
        |> map (fn (t, e, inst) => (t, c, e, inst))
      end;
  in
    (case owner_has of
      [] => cs |> maps (fn c => map (fn (t, e, inst) => (t, c, e, inst)) (entries_on ctxt c key K))
    | (_, O, _, _) :: _ => owner_has @ maps (clashing O) (remove (op =) O cs))
  end;

(*The entries with the key on the structure K, typed, read by the concepts cs (11.2 item 11):
  theirs (R1), and added to them those of the tables of instances whose instance term K is,
  never put first and never left out (6.4 (c)).  With the concept or the instance whose table
  gives each, the entry of a concept's table (none for an instance's), and the instantiation of
  the types of K in it (the identity for an instance's entry, which holds only the parameters
  matched in K).*)
fun structure_entries ctxt key cs K =
  map (fn (t, c, e, inst) => (t, c, SOME e, inst)) (concept_entries ctxt key cs K) @
  map (fn (t, i) => (t, i, NONE, I)) (instance_entries ctxt key K);

(*the displaced indexed constants of the key applied to K, where K has the type of their
  structure (2.11): each with its name, no entry, and the instantiation of the types of K*)
fun indexed_on ctxt key K =
  let val thy = Proof_Context.theory_of ctxt in
    (case registration thy key of
      SOME {indexed, ...} =>
        indexed |> map_filter (fn c =>
          let
            val T = Logic.incr_tvar (Term.maxidx_of_term K + 1) (const_type thy c);
            val maxidx = Int.max (Term.maxidx_of_term K, Term.maxidx_of_typ T);
          in
            (case try (structure_unifier thy (domain_type T, fastype_of K)) maxidx of
              SOME (tyenv, _) =>
                let val inst = Envir.norm_type tyenv
                in SOME (Const (c, inst T) $ Term.map_types inst K, c, NONE, inst) end
            | NONE => NONE)
          end)
    | NONE => [])
  end;

(*the same, read by the type of K (6.3.9, R2); where K's type is no concept type, the displaced
  indexed constants (2.11)*)
fun entries_by_type ctxt key K =
  let val thy = Proof_Context.theory_of ctxt in
    structure_entries ctxt key (concepts_on thy (fastype_of K)) K @
    (if is_some (Concept_Type.owner_of_type thy (fastype_of K)) then [] else indexed_on ctxt key K)
  end;

(*two structure terms are one structure: the same term below its major views, types and
  constraints left aside (R1)*)
fun same_structure thy (K, L) =
  let fun norm t = Concept_Type.below_major_views thy (Type.strip_constraints (Term_Position.strip_positions t))
  in Term.aconv_untyped (norm K, norm L) end;

(*The subterms of the structure term K, an outer one before those inside it, otherwise in the order
  of the text, each with the function that takes what stands at its place out of a text of K: with
  the major views directly over it.  A view over a place where K does not have it is passed.*)
fun structure_places thy K =
  let
    fun added_view f g =
      (case unconstrained g of
        v as Const (c, _) =>
          not (Term.aconv_untyped (v, f)) andalso is_some (Concept_Type.major_view thy c)
      | _ => false);
    fun dest f u =
      (case unconstrained u of
        g $ b => if added_view f g then dest f b else (g, b)
      | _ => raise TERM ("Text of another structure", [K, u]));
    fun walk (t, text) =
      cons (t, text) #>
      (case t of
        f $ a => walk (f, #1 o dest f o text) #> walk (a, #2 o dest f o text)
      | _ => I);
  in rev (walk (K, I) []) end;


(* sources *)

(*An occurrence deferred at stage ~200 (5.3 d): Var ((placeholder_name, i), T) in place of the
  trigger. Only the indexnames in the table are placeholders.*)
val placeholder_name = "_concept_placeholder";
fun is_placeholder (Var ((x, _), _)) = x = placeholder_name
  | is_placeholder _ = false;

(*A source: a structure and the concepts by which it is read.  structure: a typed term in which
  each subterm whose type stage ~200 does not know (R6.1) is a variable, with those subterms as
  written, its copies (R6.2), in the order of the variables; a structure of known type, or a
  checked one, has none.  origin: the block's own structure, or for each concept the mark that
  names it: the "C K" that messages quote, where it is written, and the constants of the context
  where a mark of the slot took effect (none for a mark of the batch being read).*)
type structure_term = {term: term, copies: (term * term) list};
fun typed_structure t : structure_term = {term = t, copies = []};
fun written_structure ({term, copies}: structure_term) = Term.subst_free copies term;
type mark_origin = {meaning: term, pos: Position.T, consts: Consts.T option};
datatype origin = Block | Marked of mark_origin list;
type source = {structure_term: structure_term, concepts: string list, origin: origin};

(*a type written in a term, checked as type inference checks it: abbreviations expanded, each
  "_" a schematic variable*)
fun checked_type ctxt W =
  (case try (Type_Infer_Context.infer_types ctxt) [Type.constraint W Term.dummy] of
    SOME [t] => SOME (fastype_of t)
  | _ => NONE);

(*the type that the context has for a variable, with a dummy for each part that is not written,
  as all of it after "fix x"; a variable with a dummy counts as undeclared.  "_::S" is read as a
  type variable*)
fun written_type ctxt x = the_default dummyT (Proof_Context.def_type ctxt (x, ~1));

(*T with its inference parameters ordinary schematic type variables, at indices from i*)
fun schematic_parameters i =
  Term.map_atyps (fn U as TVar ((x, j), S) =>
      if Type_Infer.is_param (x, j) then TVar ((unprefix "?" x, i + j), S) else U
    | U => U);

(*the same of a structure, apart from its other type variables*)
fun schematic_structure {term, copies} : structure_term =
  let val schematic = Term.map_types (schematic_parameters (Term.maxidx_of_term term + 1))
  in {term = schematic term, copies = map (apfst schematic) copies} end;

(*The copies of a structure term K (R6.1, R6.2), found on each part without its position
  constraints: an application is entered unless its head is a placeholder, a trigger or a mark; a
  constant or a declared variable stays; anything else, with its position constraints, is a copy,
  replaced by copy u (SOME i) for the bound variable i, by copy u NONE otherwise.*)
fun map_copies ctxt copy K =
  let
    val opaque_heads =
      [trigger_head, Proof_Context.implicit_structureN, Proof_Context.implicit_structure_scopeN,
       Proof_Context.implicit_structure_annotationN];
    val undeclared = Concept_Type.has_dummy o written_type ctxt;
    fun opaque_head (Const (c, _)) = member (op =) opaque_heads c
      | opaque_head u = is_placeholder u;
    fun head u = (case strip_position u of f $ _ => head f | h => h);
    fun walk u =
      (case (strip_position u, u) of
        (v as _ $ _, f $ x) =>
          if opaque_head (head v) then copy u NONE
          else walk f #-> (fn f' => walk x #>> (fn x' => f' $ x'))
      | (Const _, _) => pair u
      | (Free (x, _), _) => if undeclared x then copy u NONE else pair u
      | (Bound i, _) => copy u (SOME i)
      | _ => copy u NONE);
  in walk K end;

(*The structure of a structure term K typed by Isabelle's type inference without coercions: a
  declared variable at its declared type, a constant at an instance of its type, a written type
  checked.  Each copy u (map_copies), of the bound variable i or of none, is a new variable in
  the term at the type copy_type u i, named apart from K and the context, whose names type
  inference reads.  Where the type of K is no more than a type variable it is unified with T;
  where inference fails, K is one copy of type T.  What the inference leaves open is a schematic
  type variable of the result, never an inference parameter, which a batch would know by its name.*)
fun infer_structure ctxt copy_type T K : structure_term =
  let
    val thy = Proof_Context.theory_of ctxt;
    val used = Term.declare_free_names K (Variable.names_of ctxt);
    fun copy u i (copies, used) =
      let
        val (x, used') =
          Name.variant ("structure_" ^ string_of_int (length copies + 1) ^ "__") used;
        val v = Free (x, copy_type u i);
      in (v, (copies @ [(v, u)], used')) end;
    val (K', (copies, _)) = map_copies ctxt copy K ([], used);
    val whole = Free (#1 (Name.variant "structure_1__" used), T);
  in
    (case try (Type_Infer_Context.infer_types ctxt) [K'] of
      SOME [t] =>
        let
          val tyenv =
            (case fastype_of t of
              U as TVar _ =>
                (case try (Sign.typ_unify thy (Logic.incr_tvar (Term.maxidx_of_term t + 1) T, U))
                    (Vartab.empty, Term.maxidx_of_term t + Term.maxidx_of_typ T + 1) of
                  SOME (tyenv, _) => tyenv
                | NONE => Vartab.empty)
            | _ => Vartab.empty);
          val t' = Term.map_types (Envir.norm_type tyenv) t;
          val frees = Term.add_frees t' [];
          fun typed (Free (x, _), u) = (Free (x, the (AList.lookup (op =) frees x)), u);
        in {term = t', copies = map typed copies} end
    | _ => {term = whole, copies = [(whole, K)]})
    |> schematic_structure
  end;

(*K as read (R6.1, R6.2): a copy of a bound variable at the type in its binder's slot, like a
  declared variable (R6.1); one of a variable at what is written of its type*)
fun read_structure ctxt bound_types =
  infer_structure ctxt (fn u => fn i =>
    (case (i, strip_position u) of
      (SOME i, _) => nth bound_types i
    | (NONE, Free (x, _)) => written_type ctxt x
    | _ => dummyT));

(*8.4: the types of the variables of the checked structure K fix its type: K is a variable or
  applies one, or applies a constant whose type, as type inference takes it, has each type
  variable of its result after the arguments written in the slot of an argument so fixed; an
  abstraction is not, nor a constant the context does not know.  An argument is entered only
  where its slot has a type variable still needed.*)
fun fixed_by_variables ctxt K =
  (case strip_comb K of
    (Const (c, _), args) =>
      (case Type_Infer_Context.const_type ctxt c of
        SOME T =>
          let
            val (Ts, U) = strip_type T;
            val n = Int.min (length Ts, length args);
            fun give (A, a) needed =
              let val vs = Term.add_tvarsT A [] in
                if exists (member (op =) vs) needed andalso fixed_by_variables ctxt a
                then subtract (op =) vs needed else needed
              end;
            val needed = Term.add_tvarsT (drop n Ts ---> U) [];
          in null needed orelse null (fold give (take n Ts ~~ take n args) needed) end
      | NONE => false)
  | (Abs _, _) => false
  | _ => true);

(*8.4: the checked structure K as reading types it alone (5.5): each constant at a new instance
  of its type, a variable at its type (8.1), an abstraction at an unknown type; schematic type
  variables of a theorem pass.  None where inference fails or the type is no more than a type
  variable.*)
fun structure_alone ctxt K =
  let
    fun copy_type (Free (_, T)) _ = T
      | copy_type (Var (_, T)) _ = T
      | copy_type _ _ = dummyT;
    val {term, ...} =
      infer_structure (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) copy_type
        (TVar (("'a", 0), [])) (Term.map_aterms (fn Const (c, _) => Const (c, dummyT) | u => u) K);
  in if is_TVar (fastype_of term) then NONE else SOME term end;

(*The structure K of a mark of the concept c, read (R6.1, R6.2): at the type written for it,
  checked, else at the type of c where its type is no more than a variable*)
fun read_mark_structure ctxt bound_types c K written_type =
  let
    val scheme = Logic.varifyT_global (#scheme (Concept_Type.the_info (Proof_Context.theory_of ctxt) c));
    val T = the_default scheme (Option.mapPartial (checked_type ctxt) written_type);
  in read_structure ctxt bound_types T K end;

(*The structures of the block that the context lies in, each with its concept: the structure of
  the block of a concept; in the context of an instance the instance term and, for an instance in
  a concept whose instance term has its structure, that structure*)
fun block_structures ctxt =
  let val thy = Proof_Context.theory_of ctxt in
    (case Concept_Package.place_of ctxt of
      Concept_Package.In_Concept concept => [(concept, structure_of thy concept)]
    | Concept_Package.In_Instance x =>
        let
          val (term, concept) = Concept_Instance.instance_term_and_concept thy x;
          val host =
            (case
              (Concept_Instance.host_concept thy x,
               AList.lookup (op =) (Term.add_frees term []) "\<S>")
             of
              (SOME C, SOME T) => [(C, Free ("\<S>", T))]
            | _ => []);
        in (concept, term) :: host end
    | Concept_Package.Outside => [])
  end;

(*the structure of the block that the context lies in, or of the header being read; in an
  instance context the instance term, then the structure of the host (6.3.7 item 5), whose
  concept is that of "(in C)"*)
fun block_sources ctxt : source list =
  (case Reading_Header.get ctxt of
    SOME {concept, ...} => [(concept, structure_of (Proof_Context.theory_of ctxt) concept)]
  | NONE => block_structures ctxt)
  |> map (fn (concept, t) =>
    {structure_term = typed_structure t, concepts = [concept], origin = Block});

(*a mark C K of the slot: checked*)
fun slot_source ({term, pos, consts, ...}: Proof_Context.mark) : source =
  (case term of
    Const (c, _) $ K =>
      {structure_term = typed_structure K, concepts = [c],
       origin = Marked [{meaning = term, pos = pos, consts = SOME consts}]}
  | _ => raise TERM ("slot_source", [term]));

(*a source read from a parsed mark stored in the context: with its position*)
fun stored_source ({pos, ...}: Proof_Context.mark)
    ({structure_term, concepts, origin}: source) : source =
  {structure_term = structure_term, concepts = concepts,
   origin =
    (case origin of
      Marked [{meaning, consts, ...}] => Marked [{meaning = meaning, pos = pos, consts = consts}]
    | _ => origin)};

(*the sources that a context carries itself (marks plan 4.1 levels 2, 4 and 5): the marks of the
  proof block, the outer marks, the structures of the block*)
fun context_sources ctxt =
  let val {block, outer, ...} = Proof_Context.marks_of ctxt
  in {block = map slot_source block, outer = map slot_source outer, structures = block_sources ctxt} end;

(*levels 2 to 5 in their order, with level 3 given*)
fun in_level_order {block, outer, structures} level3 = block @ level3 @ outer @ structures;

(*R1: a source on the structure and the owner of an earlier one is merged into it*)
fun merge_sources thy (sources: source list) =
  let
    fun owner ({concepts, ...}: source) = owner_of thy (hd concepts);
    fun origins Block = []
      | origins (Marked os) = os;
    fun merge (src: source) (acc: source list) =
      (case find_index (fn s => owner s = owner src andalso
          same_structure thy (written_structure (#structure_term s), written_structure (#structure_term src))) acc of
        ~1 => acc @ [src]
      | i =>
          nth_map i (fn {structure_term, concepts, origin} =>
            let
              val new = filter_out (member (op =) concepts) (#concepts src);
              val structure_term' =
                if not (null (#copies structure_term)) andalso null (#copies (#structure_term src))
                then #structure_term src else structure_term;
              val origin' =
                (case (origin, #origin src) of
                  (Block, _) => Block
                | (Marked os, o2) =>
                    Marked (os @ (origins o2 |> filter (fn {meaning, ...} =>
                      exists (fn c => (case head_of meaning of Const (d, _) => d = c | _ => false)) new))));
            in {structure_term = structure_term', concepts = concepts @ new, origin = origin'} end)
          acc);
  in fold merge sources [] end;



(* candidates *)

(*a term on one line, for the rows of an aligned table*)
fun line_of_term ctxt = Pretty.unformatted_string_of o Syntax.pretty_term ctxt;

(*the concept fact C K, to be printed: while the header of C is read, C has no predicate yet and
  prints by its name, as in its block*)
fun printed_concept_fact ctxt C K =
  let
    val T = fastype_of K --> HOLogic.boolT;
    val in_header = (case Reading_Header.get ctxt of SOME {concept, ...} => concept = C | NONE => false);
  in (if in_header then Free (Long_Name.base_name C, T) else Const (C, T)) $ K end;

(*A candidate of an occurrence.  term: what the occurrence is read as if it is chosen, typed;
  its type variables other than those of the structure are schematic, and so are a mark's
  inference parameters unless it is linked (structure_in_candidates).  pattern: its type.
  source: its rank, the place of its source in the list, one past the last for Isabelle's default
  structure (2.11); none for what the type has of its own (the original constants of a symbol,
  Isabelle's own reading of a name here), which comes after every source, unless the exception
  of marks plan 4.1 gives Isabelle's reading of a name a rank.  concept: the concept or the
  instance by whose table the structure is read, or the displaced indexed constant (2.11); none
  exactly for what the type has of its own.  entry: the entry of that concept's table that gives
  it; none for an instance's entry, a displaced indexed constant and what the type has of its
  own.  from: where the line of a message says it comes from; made only for a message,
  because printing asks for candidates.*)
type candidate =
 {term: term, source: int option, concept: string option, entry: entry option,
  from: unit -> string, wrapped: (term * string) option};

(*the type pattern of a candidate at its position (E2): the type of its term*)
fun pattern_of (g: candidate) = fastype_of (#term g);

(*a candidate with another term and what it was before 6.11 step 2*)
fun with_term term wrapped ({source, concept, entry, from, ...}: candidate) : candidate =
  {term = term, source = source, concept = concept, entry = entry, from = from, wrapped = wrapped};

(*a candidate from the table of a concept, not of an instance*)
fun of_a_concept thy ({concept, ...}: candidate) =
  (case concept of SOME c => is_some (Concept_Type.get_info thy c) | NONE => false);


(*an entry on a structure, closed over the variables of its copies in their order (R6.2), each
  at its type in the entry; over the structure's own term where it stands for a copy (link), at
  inst, the instantiation of the structure's types in the entry*)
fun close_over inst ({copies, ...}: structure_term) t =
  fold_rev (fn (v, _) => fn u =>
      (case v of
        Free (x, T) =>
          (case find_first (fn (y, _) => y = x) (Term.add_frees u []) of
            SOME (_, U) => Term.lambda (Free (x, U)) u
          | NONE => Abs (x, T, u))
      | _ => Term.lambda (Term.map_types inst v) u))
    copies t;

(*The candidates, which are closed over the structure term K, closed over its parts too, after K;
  with the function that takes the parts out of a text of K, where there are any: the largest
  proper subterms of K in the candidates, types aside, in which a copy stands, in the order of
  structure_places.*)
fun close_over_parts thy ({term = K, copies}: structure_term) (cands: candidate list) =
  (case filter is_Free (map #1 copies) of
    [] => (cands, NONE)
  | vs =>
      let
        val has_copy = Term.exists_subterm (member Term.aconv_untyped vs);
        val used =
          Name.build_context (fold (fn g: candidate => Term.declare_free_names (#term g)) cands);
        val slots =
          tl (structure_places thy K) |> filter (has_copy o #1) |> Name.invent_names used "part";
        fun open_parts t =
          (case find_first (fn (_, (p, _)) => Term.aconv_untyped (p, t)) slots of
            SOME (x, _) => Free (x, fastype_of t)
          | NONE =>
              (case t of
                f $ a => open_parts f $ open_parts a
              | Abs (x, T, b) => Abs (x, T, open_parts b)
              | _ => t));
        val opened = map (fn g: candidate => open_parts (#term g)) cands;
        val found = fold Term.add_free_names opened [];
        val parts = filter (member (op =) found o #1) slots;
        val S = {term = K, copies = map (fn (x, (p, _)) => (Free (x, fastype_of p), p)) parts};
        fun close t =
          let val (s, b) = Term.dest_abs_global t in Term.absfree s (close_over I S b) end;
      in
        if null parts then (cands, NONE)
        else
          (map2 (fn g => fn t => with_term (close t) NONE g) cands opened,
           SOME (fn w => map (fn (_, (_, text)) => text w) parts))
      end);

(*t is one variable, under its constraints*)
fun single_variable t =
  (case Type.strip_constraints t of Free _ => true | Var _ => true | Bound _ => true | _ => false);

(*the structure term is linked (link)*)
fun linked ({term, copies}: structure_term) =
  exists (fn (v, u) => v aconv term andalso not (single_variable u)) copies;

(*The structure as the candidates of its source have it: a linked one keeps its inference
  parameters, which the batch has where the mark is written (5.5); the types of any other are
  schematic, a new instance at each reading.*)
fun structure_in_candidates S = if linked S then S else schematic_structure S;

(*the candidates that the sources give the key, in source order, before any is left out or ranked*)
fun source_candidates ctxt close (sources: source list) key : candidate list =
  let
    val thy = Proof_Context.theory_of ctxt;
    (*where the line of a message says a candidate comes from: the mark that names its concept,
      at its position; the block's structure without a position*)
    fun from_source K origin name () =
      (case origin of
        Marked os =>
          (case find_first (fn {meaning, ...} =>
              (case head_of meaning of Const (c, _) => c = name | _ => false)) os of
            SOME {meaning, pos, ...} => "from " ^ quote (line_of_term ctxt meaning) ^ Position.here pos
          | NONE => "from " ^ quote (line_of_term ctxt (printed_concept_fact ctxt name K)))
      | Block => "from " ^ quote (line_of_term ctxt (printed_concept_fact ctxt name K)));
    (*R1 and the tables of instances (structure_entries); a source with copies gives closures
      over them (R6.2)*)
    fun of_source (i, {structure_term, concepts, origin}: source) =
      let
        val S as {term = K, ...} = structure_in_candidates structure_term;
        val K' = the_default K (Concept_Type.under_views_to thy (owner_of thy (hd concepts)) K);
        (*an instance's entry comes from the source's first mark*)
        fun from name =
          from_source (written_structure S) origin
            (if is_some (Concept_Type.get_info thy name) then name else hd concepts);
      in
        structure_entries ctxt key concepts K' |> map (fn (t, name, e, inst) =>
          {term = close inst S t, source = SOME i, concept = SOME name, entry = e,
           from = from name, wrapped = NONE})
      end;
  in sources |> map_index of_source |> flat end;

(*whether Isabelle reads the bare name key as a free variable here; where a trigger records it,
  its payload says so (2.4)*)
fun reads_as_variable ctxt key = is_some (Proof_Context.lookup_free ctxt key);

(*a constant as what the type has of its own, typed*)
fun own_constant ctxt c : candidate list =
  (case Type_Infer_Context.const_type ctxt c of
    SOME T =>
      [{term = Const (c, T), source = NONE, concept = NONE, entry = NONE,
        from = K "without a structure", wrapped = NONE}]
  | NONE => []);

(*what the type of a symbol has of its own (6.1): its original constants*)
fun symbol_own ctxt key : candidate list =
  (case registration (Proof_Context.theory_of ctxt) key of
    SOME {originals = cs, ...} => maps (own_constant ctxt) cs
  | NONE => []);

(*what the type has of its own (6.1): the original constants of a symbol; the constant that
  Isabelle reads a name as here, none where it reads a free variable (variable)*)
fun type_own ctxt variable key : candidate list =
  if is_symbol_key key then symbol_own ctxt key
  else if variable then []
  else
    (case #1 (Proof_Context.check_const {proper = true, strict = false} ctxt (key, [])) of
      Const (c, _) => own_constant ctxt c
    | _ => []);

(*Isabelle's default structure (2.11): the displaced indexed constants of the key applied to it,
  at the rank given*)
fun default_candidates ctxt key rank : candidate list =
  (case (registration (Proof_Context.theory_of ctxt) key, Syntax_Trans.default_struct ctxt) of
    (SOME {indexed = _ :: _, ...}, SOME x) =>
      (case Variable.default_type ctxt x of
        SOME T =>
          let val X = Free (x, T) in
            indexed_on ctxt key X |> map (fn (t, c, _, _) =>
              {term = t, source = SOME rank, concept = SOME c, entry = NONE,
               from = fn () => "from the structure " ^ quote (line_of_term ctxt X),
               wrapped = NONE})
          end
      | NONE => [])
  | _ => []);

(*an entry of a later source on the key of an earlier one is left out; closures over copies
  are never left out (R6.3)*)
fun earlier_sources thy (sources: source list) cands =
  let
    fun typed ({source, ...}: candidate) =
      (case source of
        SOME i => i >= length sources orelse null (#copies (#structure_term (nth sources i)))
      | NONE => true);
    fun add c acc =
      if typed c andalso exists (fn c' => typed c' andalso #source c' <> #source c andalso
          Sign.typ_equiv thy (pattern_of c', pattern_of c)) acc
      then acc else acc @ [c];
  in fold add cands [] end;

(*The candidates of the sources for a bare name, without those whose term Isabelle's reading of the
  name (own) applies to more arguments (2.4): own is then an abbreviation, its right-hand side that
  term, at a type that unifies, with further arguments.  So reads a constant that uses variables of
  an unnamed context, where they are fixed (Concept_Package.declare_const); where only some of them
  are, the abbreviation abstracts over the others, which eta-contraction removes.  A candidate is
  compared below its abstractions, those over its copies, as an entry without the structure is one
  term on all structures of a type.  Below an abstraction of the entry itself its variable is
  loose, a constant function aside, so the term is no part u of the closed right-hand side, and no
  type is asked.*)
fun not_applied_here ctxt key (own: candidate list) (cands: candidate list) =
  (case (cands, is_symbol_key key, own) of
    (_ :: _, false, [{term = Const (c, _), ...}]) =>
      (case try (Consts.the_abbreviation (Proof_Context.consts_of ctxt)) c of
        SOME (_, rhs) =>
          let
            val thy = Proof_Context.theory_of ctxt;
            fun applies (u $ _) t =
                  Term.aconv_untyped (u, t) andalso
                    is_some (unifier thy (fastype_of u, fastype_of t)) orelse
                  applies u t
              | applies _ _ = false;
            val rhs' = Envir.eta_contract rhs;
          in
            cands |> filter_out (fn {term, ...}: candidate =>
              applies rhs' (Term.strip_abs_body term))
          end
      | NONE => cands)
  | _ => cands);

(*the candidates of the key from the sources, then, with default, from Isabelle's default
  structure, then own, what the type has of its own (6.1)*)
fun candidates ctxt default (own: candidate list) (sources: source list) key
    : candidate list * term list =
  let
    val thy = Proof_Context.theory_of ctxt;
    val of_sources =
      source_candidates ctxt close_over sources key @
      (if default then default_candidates ctxt key (length sources) else []);
    (*a candidate that own applies further still hides those of later sources at its type*)
    val of_sources' = earlier_sources thy sources of_sources |> not_applied_here ctxt key own;
    (*the copies: those of each source that gives a candidate, in source order*)
    val copied =
      sources |> map_index I |> map_filter (fn (i, {structure_term = {copies, ...}, ...}: source) =>
        if not (null copies) andalso exists (fn c => #source c = SOME i) of_sources'
        then SOME (i, copies) else NONE);
    val of_type = own;
    (*every candidate closed over all the copies: one from a source with copies takes its own
      slots; the other slots are vacuous, of the types of their copies, apart, their parameters
      made schematic, as a shifted one could be another of the batch; the slots are named apart
      from the candidate's frees*)
    val step = fold (fn (_, cs) => fold (Integer.max o Term.maxidx_of_term o #1) cs) copied 0 + 1;
    fun over_copies (cand as {term, source, ...}: candidate) =
      if null copied then cand
      else
        let
          val base = Term.maxidx_of_term term + 1;
          val own = (case source of SOME i => find_index (fn (j, _) => j = i) copied | NONE => ~1);
          val own_types = binder_types (fastype_of term);
          val slots =
            copied |> map_index (fn (j, (_, cs)) =>
              cs |> map_index (fn (k, (v, _)) =>
                ("copy" ^ string_of_int j ^ "_" ^ string_of_int k ^ "__",
                  if j = own then nth own_types k
                  else
                    schematic_parameters 0 (fastype_of v) |> Logic.incr_tvar (base + j * step))));
          val xss = unflat slots (map Free (Term.variant_bounds term (flat slots)));
          val body = if own >= 0 then Term.betapplys (term, nth xss own) else term;
        in with_term (fold_rev Term.lambda (flat xss) body) NONE cand end;
    (*The exception of marks plan 4.1, level 6 (6.1 consequence 3), for names: Isabelle's own
      reading of the name comes before the first source where a mark took effect while the name
      did not read so; from there on the sources come one rank later.  Marks of the batch and
      the block's structures took effect nowhere else, so they never move the reading.*)
    val cut =
      (case (is_symbol_key key, of_type) of
        (false, [{term = Const (c, _), ...}]) =>
          let
            fun later_constant ({origin = Marked os, ...}: source) =
                  (case find_first (is_some o #consts) os of
                    SOME {consts = SOME cs, ...} =>
                      (case try (#1 o Consts.check_const (Context.Proof ctxt) cs) (key, []) of
                        SOME (Const (c', _)) => c' <> c
                      | _ => true)
                  | _ => false)
              | later_constant _ = false;
          in (case find_index later_constant sources of ~1 => NONE | k => SOME k) end
      | _ => NONE);
    fun rank ({term, source, concept, entry, from, wrapped}: candidate) : candidate =
      {term = term, concept = concept, entry = entry, from = from, wrapped = wrapped,
       source =
        (case (source, cut) of
          (SOME i, SOME k) => SOME (if i < k then i else i + 1)
        | (NONE, SOME k) => SOME k
        | _ => source)};
  in (map (rank o over_copies) (of_sources' @ of_type), maps (map #2 o #2) copied) end;

(*what reading the bare key gives here: the candidates of the sources, then of Isabelle's default
  structure, then what the type has of its own; with the copies*)
fun bare_candidates ctxt sources key =
  candidates ctxt true (type_own ctxt (reads_as_variable ctxt key) key) sources key;

(*k\<^bsub>r\<^esub> where r is the structure of the sources srcs (6.4 (c) item 2): their candidates,
  with their copies; never what the type has of its own*)
fun candidates_of_sources ctxt srcs key = candidates ctxt false [] srcs key;

(*The candidates of the implicit form in a search pattern (5.11 item 1), in the same order at
  every occurrence: what the type has of its own; the entries of each concept with the key, on a
  structure variable of the concept's type; those of each instance, its parameters such
  variables; each displaced indexed constant, on such a variable of a type not known; each typed
  term once.  i: the index of those variables, which no other occurrence has; it is kept out of
  their types*)
fun search_candidates ctxt i variable key : candidate list =
  let
    val thy = Proof_Context.theory_of ctxt;
    val on = curry Var ("S", 0);
    (*a variable of the occurrence: at the occurrence's index, and of a name that no text can
      write, as placeholder_name*)
    fun own (x, j) = ("_" ^ x, i + j);
    fun candidate concept entry t =
      {term = Term.map_aterms (fn Var (xj, T) => Var (own xj, T) | u => u) t,
       source = NONE, concept = SOME concept, entry = entry, from = K "", wrapped = NONE};
    fun of_concept c =
      entries_on ctxt c key (on (Logic.varifyT_global (#scheme (Concept_Type.the_info thy c))))
      |> map (fn (t, e, _) => candidate c (SOME e) t);
  in
    type_own ctxt variable key @
    maps of_concept (concepts_with_key thy key) @
    map (fn (instance, {term, ...}: instance_entry) => candidate instance NONE term)
      (instances_with_key thy key) @
    map (fn (t, c, _, _) => candidate c NONE t) (indexed_on ctxt key (on (TVar (("'a", 0), []))))
    |> distinct (op aconv o apply2 #term)
  end;

(*an instance's entries only add to those of concepts: where no concept of the sources has the
  key, reading goes on by type (item 3)*)
fun read_by_type thy cands = not (exists (of_a_concept thy) cands);



(*The order of the candidates of the key (R4, E2): an earlier source before a later one; within
  one table, for a symbol, the more specific pattern first: the entries of one concept or instance
  on one source or on the written structure, or what the type has of its own; none between
  tables.  Two entries of one name in one table are a conflict that no command wrote, and have no
  order (6.16, 6.12 (6)).*)
fun precedes thy key (g: candidate) (h: candidate) =
  let
    val within =
      is_symbol_key key andalso #concept g = #concept h andalso
      strict_instance thy (pattern_of g, pattern_of h);
  in
    (case (#source g, #source h) of
      (SOME i, SOME j) => i < j orelse (i = j andalso within)
    | (SOME _, NONE) => true
    | (NONE, SOME _) => false
    | (NONE, NONE) => within)
  end;

(*The sort of a new variable of the anti-unifier for its parts Ts (E2): concept where all are
  types of concepts; else base_sort where all have it; else none.  Deciding needs no class, so
  there base_sort is empty: E2 asks at the type where each other candidate reads (examine).  A
  search pattern keeps the type, so there base_sort is the base sort of the object logic (5.11
  item 4).*)
fun common_sort thy base_sort Ts =
  if forall (is_some o Concept_Type.owner_of_type thy) Ts then [\<^class>\<open>concept\<close>]
  else if forall (fn T => Sign.of_sort thy (T, base_sort)) Ts then base_sort
  else [];

(*The least general type of which every T is an instance.  A new variable stands for the same
  list of different parts everywhere, with the sort common_sort gives.*)
fun anti_unify thy base_sort (fresh: int -> sort -> typ) Ts =
  let
    val Ts' = #1 (fold_map (fn T => fn i => (Logic.incr_tvar i T, i + Term.maxidx_of_typ T + 1)) Ts 0);
    fun var Us (tab, n) =
      (case AList.lookup (op =) tab Us of
        SOME U => (U, (tab, n))
      | NONE =>
          let val U = fresh n (common_sort thy base_sort Us)
          in (U, ((Us, U) :: tab, n + 1)) end);
    fun au (Us as Type (a, Vs) :: rest) acc =
          if forall (fn Type (b, Ws) => b = a andalso length Ws = length Vs | _ => false) rest then
            fold_map (fn j => au (map (fn Type (_, Ws) => nth Ws j | _ => raise Match) Us))
              (0 upto length Vs - 1) acc
            |>> (fn Ws => Type (a, Ws))
          else var Us acc
      | au (Us as (T as TFree _) :: rest) acc =
          if forall (fn U => U = T) rest then (T, acc) else var Us acc
      | au Us acc = var Us acc;
  in #1 (au Ts' ([], 0)) end;

fun schematic_fresh n S = TVar (("'c" ^ string_of_int n, 0), S);

(*The inference parameter that zone D makes of a type variable x.  Only zone D gives its name, and
  the name is a fixed one-to-one function of x, as equal names mean one parameter.*)
val own_prefix = "'_concept_";
fun own_param i (x, S) = Type_Infer.param i (own_prefix ^ x, S);
fun is_own_param (x, _: int) = String.isPrefix ("?" ^ own_prefix) x;

(*A type written into a term for inference: its type variables are fresh parameters.  Those that
  are zone D's own parameters stay, as they stand in the batch: a candidate has the ones of its
  source where that is linked (structure_in_candidates).*)
fun parameters i =
  Term.map_atyps
    (fn TVar ((x, j), S) =>
        if is_own_param (x, j) then raise Same.SAME else own_param (i + j) (x, S)
      | _ => raise Same.SAME);

(*at least the number of indices from i on that the types of t take, written with parameters i*)
fun span t = Term.fold_types Term.maxidx_typ t ~1 + 2;

(*the first of the indices that t takes, from the counter next of the batch*)
fun fresh_for next t = let val i = ! next in next := i + span t; i end;

(*an index above every index of the batch, of variables and of inference parameters*)
fun next_index ts =
  Int.max (fold (Integer.max o Term.maxidx_of_term) ts ~1, Type_Infer.param_maxidx_of ts) + 1;


(* placeholders *)

(*copies: the number of leading copies of structure terms (R6.2): the placeholder is applied to
  them before its operands, and each candidate is a closed abstraction over them*)
type placeholder =
 {key: string, positions: Term_Position.T list, operands: int,
  candidates: candidate list, copies: int, copies_written: term list,
  copy_positions: unit -> Position.T list,
  (*the subscript as written, how to print it from the first argument, and whether its
    type was not wholly known at lookup (5.4)*)
  form: (term * (term -> term) * bool) form,
  (*the parts of the written structure that the candidates need (close_over_parts), the copies
    after the structure: taken from it as it stands*)
  parts: (term -> term list) option,
  (*the marks on the written structure, read by type as none of them provides the key (B10): the
    meaning of each and where it is written*)
  unprovided: (term * Position.T) list};

structure Placeholders = Proof_Data
(
  type T = placeholder Vartab.table;
  fun init _ = Vartab.empty;
);

(*a reading that asks only whether the types fit: an occurrence that types do not decide is
  no error (E1 (d))*)
structure Type_Fit = Proof_Data
(
  type T = bool;
  fun init _ = false;
);

fun type_fit_reading ctxt =
  ctxt |> Type_Fit.put true |> Proof_Context.allow_dummies |> Context_Position.set_visible false;

(*The reading of a search pattern (5.11), which only read_search_pattern switches on.  Search:
  in every check of one read, including parse translations' checks of a part and Pure's checks
  of the trees; its variable: the read's next free index and its placeholders, which stage ~200
  goes on from and writes back.  In_Case_Pattern: in the pattern of a case clause, where an
  occurrence in the implicit form keeps what the type has of its own*)
datatype search =
  No_Search | Search of (int * placeholder Vartab.table) Synchronized.var | In_Case_Pattern;

structure Search_Pattern = Proof_Data
(
  type T = search;
  fun init _ = No_Search;
);

fun searching ctxt = (case Search_Pattern.get ctxt of No_Search => false | _ => true);

(*level 3 of the statement being checked, its brackets and its marks for the whole statement, for
  the messages and reports of the check (P1.7) and the bare field names of record syntax (2.4): as
  its reading has them; where it reads no marks, as parsed_sources reads them, once and only when
  asked (8.5)*)
datatype statement_sources = Read of source list | Parsed of source list lazy;
structure Statement_Sources = Proof_Data (type T = statement_sources option fun init _ = NONE);

datatype examined = Decided of int | Refined of typ | Waiting;

(*The candidates whose patterns can still be instances of tau, the type of the occurrence by
  now, with their places in the list*)
fun remaining thy (cands: candidate list) tau =
  map_index I cands |> filter (fn (_, g) => is_some (unifier thy (tau, pattern_of g)));

(*g matches T: T is an instance of its pattern, the variables of T taken as fixed*)
fun matches thy T (g: candidate) = instance thy (T, pattern_of g);

(*k reads where h does at an occurrence of type tau, env being what unifier gives for tau and the
  pattern of h: k matches the type that h gives the occurrence, and where both are wrapped (5.10)
  also the type of the structure that h gives there*)
fun covers thy tau env (k: candidate) (h: candidate) =
  matches thy (Envir.norm_type env tau) k andalso
  (case (#wrapped k, #wrapped h) of
    (SOME (t, _), SOME (u, _)) =>
      instance thy (Envir.norm_type env (apart tau (fastype_of u)), fastype_of t)
  | _ => true);

(*E2: the occurrence is decided as g where every completion of its type that has a reading
  reads it as g*)
fun examine thy key (cands: candidate list) tau =
  let
    val rest = remaining thy cands tau;
    fun same_or_instance (h: candidate) (g: candidate) = term_instance thy (#term h, #term g);
    fun cannot_win g (h: candidate) =
      (case unifier thy (tau, pattern_of h) of
        SOME (env, _) =>
          exists (fn (_, k) =>
            precedes thy key k h andalso same_or_instance k g andalso covers thy tau env k h) rest
      | NONE => true);
    fun decides (_, g) = forall (fn (_, h) => same_or_instance h g orelse cannot_win g h) rest;
  in
    (case find_first decides rest of
      SOME (i, _) => Decided i
    | NONE =>
        if null rest then Waiting
        else
          let val au = anti_unify thy [] schematic_fresh (map (pattern_of o #2) rest)
          in if instance thy (tau, au) then Waiting else Refined au end)
  end;

(*E2, examining together, where examining alone has stalled: on the types of the undecided
  placeholders, a candidate g of one that shares a type variable with another is tried (its type
  unified with P(g), then all examined until nothing changes) and goes where the try fails.  The
  choices found, or NONE where no combination of candidates fits.*)
fun examine_together thy (phs: (string * candidate list * typ) list) : int option list option =
  let
    exception NO_READING;
    fun unify (T, U) (env, idx) =
      let val U' = Logic.incr_tvar (idx + 1) U
      in Sign.typ_unify thy (T, U') (env, Term.maxidx_typ U' idx) handle Type.TUNIFY => raise NO_READING end;
    fun typ (env, _) i = Envir.norm_type env (#3 (nth phs i));
    (*every undecided placeholder looked at on the same types; the unifications after*)
    fun look (types, places) =
      let
        fun at (i, (NONE, gs)) =
              let
                val T = typ types i;
                val gs' = filter (fn (_, g) => is_some (unifier thy (T, pattern_of g))) gs;
                val _ = null gs' andalso raise NO_READING;
              in
                (case examine thy (#1 (nth phs i)) (map #2 gs') T of
                  Decided k => let val (n, g) = nth gs' k in ((SOME n, [(n, g)]), unify (T, pattern_of g), true) end
                | Refined V => ((NONE, gs'), unify (T, V), true)
                | Waiting => ((NONE, gs'), I, length gs' < length gs))
              end
          | at (_, place) = (place, I, false);
        val results = map_index at places;
      in ((fold #2 results types, map #1 results), exists #3 results) end;
    fun settle state = (case look state of (state', true) => settle state' | (state', false) => state');
    fun fails (types, places) i (n, g: candidate) =
      (settle (unify (typ types i, pattern_of g) types, nth_map i (K (SOME n, [(n, g)])) places); false)
        handle NO_READING => true;
    fun together state =
      let
        val state' as (types, places) = settle state;
        fun tvars i = Term.add_tvarsT (typ types i) [];
        fun shared i =
          exists (fn (j, (c, _)) => j <> i andalso is_none c andalso exists (member (op =) (tvars j)) (tvars i))
            (map_index I places);
        val places' = places |> map_index (fn (i, (NONE, gs)) =>
              (NONE, if shared i then filter_out (fails state' i) gs else gs)
          | (_, place) => place);
      in if map (length o #2) places' = map (length o #2) places then state' else together (types, places') end;
    val start =
      ((Vartab.empty, fold (Integer.max o Term.maxidx_of_typ o #3) phs 0),
        map (fn (_, cands, _) => (NONE, map_index I cands)) phs);
  in SOME (map #1 (#2 (together start))) handle NO_READING => NONE end;


(* positions *)

(*the positions that a position constraint stands for, in the order of the text: a parameter in
  a check, a position type in a parsed term (as is_position)*)
fun positions_of ctxt (Type ("fun", [U, _])) =
      (if Term_Position.detect_positionT U then Term_Position.decode_positionT U
       else Syntax_Phases.check_positions ctxt U)
      |> filter (Position.is_reported o #pos)
      |> sort (int_ord o apply2 (the_default 0 o Position.offset_of o #pos))
  | positions_of _ _ = [];

(*the first position in a pre-term, that of a placeholder from the table; in a concept fact C K:
  of C, or of K where C is not written (5.10)*)
fun first_pos ctxt e =
  let
    fun first (Const ("_type_constraint_", T) $ u) =
          (case positions_of ctxt T of {pos, ...} :: _ => SOME pos | [] => first u)
      | first (t $ u) = (case first t of NONE => first u | pos => pos)
      | first (Abs (_, _, t)) = first t
      | first (Var (xi, _)) =
          (case Vartab.lookup (Placeholders.get ctxt) xi of
            SOME ({positions = {pos, ...} :: _, ...}: placeholder) => SOME pos
          | _ => NONE)
      | first _ = NONE;
  in the_default Position.none (first e) end;

fun here (ps: Term_Position.T list) =
  (case ps of {pos, ...} :: _ => Position.here pos | [] => "");


(* printing in messages *)

(*a pre-term as the user wrote it, for messages: without types other than the written ones,
  and without the constraints that say nothing but positions, as those of a variable and of a
  binder, in a check or in a parsed term (as is_position); a placeholder keeps its type, by which
  it prints as written*)
fun as_written ((c as Const ("_type_constraint_", Type ("fun", [T, _]))) $ u) =
      let
        fun positions_only (Type ("fun", [U, V])) = positions_only U andalso positions_only V
          | positions_only U =
              U = dummyT orelse Type_Infer.is_paramT U orelse Term_Position.detect_positionT U;
      in if positions_only T then as_written u else c $ as_written u end
  | as_written (t $ u) = as_written t $ as_written u
  | as_written (Abs (x, _, b)) = Abs (x, dummyT, as_written b)
  | as_written (Const (c, _)) = Const (c, dummyT)
  | as_written (Free (x, _)) = Free (x, dummyT)
  | as_written (v as Var (xi, _)) = if is_placeholder v then v else Var (xi, dummyT)
  | as_written t = t;

(*An occurrence as a message quotes it, in the form written; a written structure as written,
  printed in the given context, which externs its fixed variables*)
fun quoted ctxt key (form: term form) =
  written_key_with (Proof_Context.theory_of ctxt)
    (map_form (fn r => Syntax.string_of_term ctxt (as_written r)) form) key;

(*an occurrence as the subject of a message*)
fun subject ctxt ps key (form: term form) =
  (if is_symbol_key key then "Notation " else "The name ") ^ quote (quoted ctxt key form) ^ here ps;

(*the first line where an occurrence cannot be resolved*)
fun unresolved ctxt ps key form reason = subject ctxt ps key form ^ " cannot be resolved: " ^ reason;

(*the advice for a name meant as a variable (12.2, 12.3), after the words lead: to fix it; in an
  assumption of a header, which closes over it, to bind it; none in the right side of a where of
  a header, where a name is never a variable (6.4)*)
fun variable_advice ctxt lead key =
  (case Option.map #statement (Reading_Header.get ctxt) of
    NONE => SOME "please fix it first"
  | SOME Where_Right_Side => NONE
  | SOME _ => SOME ("please bind it with " ^ quote ("\<And>" ^ key ^ ".") ^ " or use another name"))
  |> Option.map (fn advice => lead ^ " " ^ quote key ^ " is meant as a variable, " ^ advice);

(*a name may be meant as a variable; a symbol never is*)
fun or_variable ctxt key =
  if is_symbol_key key then "" else the_default "" (variable_advice ctxt "; or if" key);

(*a key at ps that cannot be resolved inside the concept fact meaning at pos, which a concept
  fact read after it provides, on the structure K: R3, and class 4 of a header (H1.2)*)
fun resolved_later_text ctxt ps key meaning pos K =
  subject ctxt ps key Implicit_Form ^
    " cannot be resolved inside " ^ quote (line_of_term ctxt meaning) ^ Position.here pos ^
    "\nPlease write its structure: " ^ quote (quoted ctxt key (Explicit_Form K)) ^
    or_variable ctxt key;

(*R2.2: no concept on the type T of the written structure s provides the key; T printed as
  T_text.  For a name, a line for each view with a qualifier of those concepts, their own or along
  their major chains, whose concept provides it (12.2)*)
fun no_concept_provides ctxt key T T_text s =
  let
    val thy = Proof_Context.theory_of ctxt;
    val components =
      if is_symbol_key key then []
      else
        concepts_on thy T |> maps (Concept_Type.components thy) |> map_filter
          (fn {name, parent = SOME (_, p), ...} => if provides ctxt p key then SOME name else NONE
            | _ => NONE)
        |> distinct (op =);
    fun component q =
      quote key ^ " is a name of the component " ^ quote q ^ " of " ^ quote s ^
        "; please write the structure: " ^
        quote (written_key_with thy (Explicit_Form (written_key_with thy (Explicit_Form s) q)) key);
  in
    cat_lines
      (("no concept with the type " ^ quote T_text ^ " of " ^ quote s ^ " provides " ^
        quote (written_key thy key)) :: map component components)
  end;


(*a type on one line, with schematic variables renamed; the sort of one is shown where it is
  not the default, at its first occurrence*)
fun string_of_type ctxt {sorts} T =
  let
    val default = Sign.defaultS (Proof_Context.theory_of ctxt);
    fun strip (TFree (a, _)) seen = (TFree (a, dummyS), seen)
      | strip (TVar (xi, S)) seen =
          if not sorts orelse member (op =) seen xi orelse S = default orelse null S
          then (TVar (xi, dummyS), seen) else (TVar (xi, S), xi :: seen)
      | strip (Type (a, Ts)) seen = fold_map strip Ts seen |>> (fn Ts' => Type (a, Ts'));
    val T' = #1 (strip (canonical_tvars T) []);
  in Pretty.unformatted_string_of (Syntax.pretty_typ (Config.put show_sorts true ctxt) T') end;

(*the first line where no candidate fits the type T of an occurrence (12.2)*)
fun no_fit ctxt ps key form T =
  unresolved ctxt ps key form
    ("no candidate fits its type " ^ quote (string_of_type ctxt {sorts = false} T));

(*candidate lines: the terms, their types and what follows the types, in aligned columns (10.1)*)
fun aligned_rows rows =
  let
    val w1 = fold (Integer.max o width o #1) rows 0;
    val w2 = fold (Integer.max o width o #2) rows 0;
  in map (fn (a, b, c) => "  " ^ pad w1 a ^ "  : " ^ (if c = "" then b else pad w2 b ^ "    " ^ c)) rows end;

(*the lines of candidates, each with the text of its term and whether that reads back, one for
  those of the same typed term, with the first one's origin (12.1), as reading takes them for one;
  at: the type that a line shows and the condition that it adds to where the candidate comes
  from*)
fun candidate_lines ctxt (at: candidate -> typ * string option)
    (cands: (candidate * (string * bool)) list) =
  let
    fun row (g as {from, ...}: candidate, (text, _)) =
      let
        val (T, condition) = at g;
        val origin = commas (filter_out (fn s => s = "") [from ()] @ the_list condition);
      in
        (text, string_of_type ctxt {sorts = true} T, if origin = "" then "" else "(" ^ origin ^ ")")
      end;
    fun same_term ((g: candidate, _), (h: candidate, _)) = #term g aconv #term h;
  in "Candidates:" :: aligned_rows (map row (distinct same_term cands)) end;

(*the copy types unified with the first argument types of the type P, apart from them; maxidx:
  above every index of both*)
fun copies_unifier thy (copy_types: typ list) P maxidx =
  try (fold (Sign.typ_unify thy) (copy_types ~~ take (length copy_types) (binder_types P)))
    (Vartab.empty, maxidx);

(*a candidate's type after the copies, at their types in the occurrence (10.1: the candidates on
  the type of the structure); NONE where it does not fit them*)
fun after_copies thy (copy_types: typ list) (g: candidate) =
  let val P = apart (copy_types ---> propT) (pattern_of g) in
    copies_unifier thy copy_types P (Term.maxidx_of_typ (copy_types ---> P))
    |> Option.map (fn (env, _) => Envir.norm_type env (funpow (length copy_types) range_type P))
  end;

(*a candidate's line shows the type of its operands, at the types of the copies*)
fun of_operands thy copy_types g = (the (after_copies thy copy_types g), NONE);


(* the final check: what an occurrence that no type decided is reported as *)

(*a candidate's term at the type tau, an instance of its pattern; the type variables that only
  the term has apart from those of tau*)
fun at_type thy ({term, ...}: candidate) tau =
  let
    val k = Term.maxidx_of_typ tau + 1;
    val env = Sign.typ_match thy (Logic.incr_tvar k (fastype_of term), tau) Vartab.empty;
  in Envir.subst_term_types env (Term.map_types (Logic.incr_tvar k) term) end;

(*the variables of the binders above an occurrence, outermost first, and the context to read a text
  there: an inner binder hides what has its name.  It has the marks of the context, not those of the
  statement, reads no search pattern, and prints the types in a text, not as markup.*)
fun occurrence_context ctxt (binders: (string * typ) list) =
  ctxt
  |> Placeholders.put Vartab.empty
  |> Search_Pattern.put No_Search
  |> type_fit_reading
  |> Config.put show_markup false
  |> Proof_Context.set_mode Proof_Context.mode_schematic
  |> Variable.set_body true
  |> Variable.variant_fixes (map #1 binders)
  |>> (fn xs => map2 (fn x => fn (_, T) => Free (x, T)) xs binders);

(*the text reads in ctxt, at the type T, as the term t, with types that instantiate those of t*)
fun reads_back ctxt T t text =
  let
    val checked =
      Syntax.check_term ctxt #> singleton (Variable.polymorphic ctxt) #> Envir.beta_eta_contract;
    fun read () = Syntax.parse_term ctxt (XML.content_of (YXML.parse_body text));
  in
    the_default false
      (try (fn () =>
        term_instance (Proof_Context.theory_of ctxt)
          (checked (Type.constraint T (read ())), checked t)) ())
  end;

(*the constants of t written by their names, without notation*)
fun constants_by_name ctxt =
  Term.map_aterms (fn t as Const (c, T) =>
      if c = "_type_constraint_" then t else Free (Proof_Context.extern_const ctxt c, T)
    | t => t);

(*the end of the first line of an ambiguity where a concept binds the key in two or more
  theories (12.2), the theories in the order of the candidate lines*)
fun bound_in_theories concept theories =
  ": concept " ^ quote (Long_Name.base_name concept) ^ " binds it in the theories " ^
  Concept_Type.commas_and (map quote theories);

(*occurrence: the binders above the placeholder in the inferred term, and its copies there*)
fun final_message ctxt
    ({key, positions, operands, candidates, copies, copies_written, copy_positions, form, parts,
      unprovided}: placeholder) tau0
    (occurrence: ((string * typ) list * term list) option) =
  let
    val thy = Proof_Context.theory_of ctxt;
    (*tau is final: an open variable without a class has the base sort of the object logic, as
      inference gives it next (Type_Infer.fixate)*)
    val base_sorts =
      (case Object_Logic.get_base_sort ctxt of
        SOME S => Term.map_atyps (fn TVar (xi, []) => TVar (xi, S) | U => U)
      | NONE => I);
    val tau = base_sorts tau0;
    val symbol = is_symbol_key key;
    val str = string_of_type ctxt {sorts = false};
    (*the copies that candidate lines apply their candidates to: as inferred where closed, else
      as written*)
    val closed_copies =
      (case occurrence of
        SOME (_, cs) => if exists Term.is_open cs then NONE else SOME cs
      | NONE => NONE);
    val copies_for_lines = the_default copies_written closed_copies;
    fun apply cs t = Envir.beta_norm (Term.betapplys (t, cs));
    val operand_type = funpow copies range_type tau;
    val copy_types = take copies (binder_types tau);
    val rest = map #2 (remaining thy candidates tau);
    val matching = filter (matches thy tau) rest;
    val unordered_pair =
      exists (fn g => exists (fn h =>
        not (term_instance thy (#term g, #term h)) andalso not (term_instance thy (#term h, #term g))
          andalso not (precedes thy key g h) andalso not (precedes thy key h g)) matching) matching;
    (*two terms of one table on one key, the same type pattern (6.3.3 item 2)*)
    val two_terms =
      exists (fn g => exists (fn h =>
        is_some (#concept g) andalso #concept g = #concept h andalso
        not (#term g aconv #term h) andalso
        canonical_tvars (pattern_of g) = canonical_tvars (pattern_of h)) matching) matching;
    val here = here positions;
    val what = if symbol then "Ambiguous notation " else "Ambiguous name ";
    (*the key is excluded in the candidate lines: Isabelle's own reading of the name prints
      with a longer name (6.8 P2; 10.1)*)
    val lines_ctxt = if symbol then ctxt else Proof_Context.exclude_consts (Symset.make [key]) ctxt;
    fun stock_text ctxt' cs ({term, ...}: candidate) =
      line_of_term (Config.put folding false ctxt') (apply cs term);
    val text = stock_text lines_ctxt copies_for_lines;
    fun lines at = candidate_lines lines_ctxt at o map (fn g => (g, (text g, true)));
    (*the type of the written structure, the first copy*)
    val structure_type = (case binder_types tau of T :: _ => if copies > 0 then SOME T else NONE | [] => NONE);
    val written = quoted ctxt key (map_form #1 form);
    val structure_written =
      (case form of
        Explicit_Form w => SOME w
      | Implicit_Form => NONE
      | Emptyset_Index => NONE);
    (*the written structure is one copy, read by type, its type not wholly known at -200 (R2.3,
      5.4)*)
    val whole_copy =
      (case structure_written of
        SOME (_, _, unknown) => unknown
      | _ => false);
    val fitting = filter (is_some o after_copies thy copy_types) candidates;
    (*R2.3: the structure's type was not wholly known at -200, and its type now is not one of a
      candidate: it has no type constructor, or no candidate fits it while one has its type
      constructor (which then came from the candidates or from the part of the type written)*)
    val by_candidates =
      (case structure_type of
        SOME (Type (c, _)) =>
          null fitting andalso
          exists (fn g => (case binder_types (pattern_of g) of Type (d, _) :: _ => c = d | _ => false))
            candidates
      | SOME _ => true
      | NONE => false);
    (*6.12 (6): the matching meanings are read by one concept, in whose table a concept binds the
      key in two or more theories that do not import each other; the declaring concept and the
      theories of its entries that the matching meanings come from, by their names, in the order
      of the candidate lines (12.2)*)
    fun bound_in () =
      (case distinct (op =) (map #concept matching) of
        [SOME c] =>
          if is_none (Concept_Type.get_info thy c) then NONE
          else
            (*one key of a concept with entries from several theories: they all count only after
              a merge*)
            map_filter #entry matching
            |> partition_eq (fn (e1, e2) =>
                #concept e1 = #concept e2 andalso key_of (entry_key e1) = key_of (entry_key e2))
            |> get_first (fn entries =>
                (case distinct (op =) (map_filter (Option.map (Long_Name.base_name o #theory) o #id) entries) of
                  theories as _ :: _ :: _ => SOME (#concept (hd entries), theories)
                | _ => NONE))
      | _ => NONE);
  in
    if whole_copy andalso by_candidates then
      let
        (*the structure without the type written around it, which the first line keeps*)
        val s = unconstrained (#1 (the structure_written));
        val stock = Config.put folding false ctxt;
        (*a candidate holds for any type arguments: its type variables print as 'a, as in the
          approved text; the parts of a type renamed once, so that the columns share the names*)
        fun str_free T =
          string_of_type ctxt {sorts = false}
            (Term.map_atyps (fn TVar ((a, _), S) => TFree (a, S) | U => U) T);
        (*where the operands exclude every candidate, all of them are listed (10.1 A1)*)
        val rows =
          (if null rest then candidates else rest) |> map (fn {term, ...} =>
            let
              (*from the structure to what the copies leave*)
              val T = fastype_of term;
              val pattern' = canonical_tvars (domain_type T --> funpow copies range_type T);
            in
              (line_of_term stock (apply (s :: tl copies_written) term),
               str_free (range_type pattern'),
               "(if " ^ line_of_term ctxt s ^ " :: " ^ str_free (domain_type pattern') ^ ")")
            end)
          |> distinct (op =);
        val first =
          if null rest then no_fit ctxt positions key (map_form #1 form) operand_type
          else
            what ^ quote written ^ here ^ ": the type of " ^ quote (Syntax.string_of_term ctxt s) ^
              " is not determined";
      in
        cat_lines
          (first :: "Candidates:" :: aligned_rows rows @
           ["Please annotate " ^ quote (Syntax.string_of_term ctxt s) ^ " with its type"])
      end
    else if unordered_pair andalso
      (not symbol orelse not (forall (fn g => #concept g = #concept (hd matching)) matching) orelse
        two_terms)
    then
      (*two meanings: of different concepts, by type (R2.2, 6.3.9) or on one structure (R1); or
        of one concept bound in several theories (6.12 (6)); of a name, always, and of one symbol
        key of one table, as two entries of one key in one table are a conflict that no command
        wrote; printed by zone D's printing*)
      let
        (*the candidate applied to the structure, at the type of the occurrence, for D's
          printing, which then prints the candidates apart: without copies the candidate already
          holds the structure; a closure takes the inferred copies where they are closed, else
          the copies as written*)
        fun applied (g: candidate) =
          if copies = 0 then the_default (#term g) (try (at_type thy g) tau)
          else
            (case (closed_copies, try (at_type thy g) tau) of
              (SOME cs, SOME t) => apply (map Type.strip_constraints cs) t
            | _ => apply copies_written (#term g));
        val rows =
          matching |> map (fn g =>
            let val u = applied g
            in (line_of_term ctxt u, string_of_type ctxt {sorts = false} (fastype_of u), "") end)
          |> distinct (op =);
        (*B10: the marks on the structure that do not provide the key; no hint, as there is more
          than one way out*)
        val header =
          (case bound_in () of
            SOME (c, theories) =>
              what ^ quote written ^ here ^ bound_in_theories c theories
          | NONE =>
          if null unprovided then what ^ quote written ^ here
          else
            what ^ quote written ^ here ^ ": " ^
            Concept_Type.commas_and
              (map (fn (m, pos) => quote (line_of_term ctxt m) ^ Position.here pos) unprovided) ^
            (if length unprovided = 1 then " does not provide " else " do not provide ") ^
            quote (written_key thy key));
      in
        cat_lines
          (header :: "Candidates:" :: aligned_rows rows @
           (if null unprovided then ["Please write one of the above terms"] else []))
      end
    else if whole_copy andalso null fitting then
      (*R2.2, the type of the structure known only now*)
      unresolved ctxt positions key (map_form #1 form)
        (no_concept_provides ctxt key (the structure_type) (str (the structure_type))
          (Syntax.string_of_term ctxt (#1 (the structure_written))))
    else if null rest then
      cat_lines
        (no_fit ctxt positions key (map_form #1 form) operand_type ::
         lines (of_operands thy copy_types) fitting @
         (*a name written with a structure is never a variable (6.4)*)
         (if symbol orelse is_some structure_written then []
          else the_list (variable_advice ctxt "If" key)))
    else if unordered_pair then
      cat_lines
        ((what ^ quote written ^ here ^ ": the overloaded " ^ quote (written_key thy key) ^
          " has multiple bindings that match the type " ^ quote (str operand_type) ^
          " of this occurrence, and none of them is more specific") ::
         lines (of_operands thy copy_types) matching @
         ["Please write the intended term directly instead of the notation"])
    else
      (*the type is not determined (E2, the final check).  Where the type of the occurrence is
        determined, the type variables of tau lie in the types of the leading copies, and the
        remaining candidates that do not match need them (R6.4): several terms fit, each line
        saying the type its copy needs, and the user writes one.  Else B7, which asks for the
        open type at the occurrence.*)
      let
        (*the first leading copy, no part of a written structure, whose type has a type variable
          of tau that unifying tau with the pattern of g instantiates, and its type under that
          unification*)
        fun open_copy_at (g: candidate) =
          (case unifier thy (tau, pattern_of g) of
            NONE => NONE
          | SOME (env, _) =>
              let
                val image = map (fn v => (v, Envir.norm_type env (TVar v))) (Term.add_tvarsT tau []);
                fun instantiated (v as (_, S), T) =
                  (case T of
                    TVar (_, S') => S' <> S orelse exists (fn (w, U) => w <> v andalso U = T) image
                  | _ => true);
                val vs = map #1 (filter instantiated image);
              in
                (case
                  find_index (exists_subtype (fn TVar v => member (op =) vs v | _ => false))
                    (take (if is_some parts then 1 else copies) copy_types)
                 of
                  ~1 => NONE
                | k => SOME (k, Envir.norm_type env (nth copy_types k)))
              end);
        val copy_open =
          not (exists_subtype is_TVar operand_type) andalso
          is_some (Option.mapPartial open_copy_at (find_first (not o matches thy tau) rest));
        (*the unifier of tau and the pattern of a remaining candidate*)
        fun env_at (g: candidate) = #1 (the (unifier thy (tau, pattern_of g)));
        (*two wrapped candidates, neither of which reads where the other does: the structures
          they give differ in type (5.10)*)
        val wrapped_apart =
          let
            val wrapped = filter (is_some o #wrapped) matching;
            fun covered k h = precedes thy key k h andalso covers thy tau (env_at h) k h;
          in
            exists (fn g => exists (fn h =>
              not (#term g aconv #term h) andalso not (covered g h) andalso not (covered h g))
              wrapped) wrapped
          end;
        (*a line at the type that the occurrence has where it reads as the candidate; one that
          does not match says which type its copy would need (one that matches instantiates
          nothing of tau), the type variables left in it written "_"*)
        fun at_occurrence (g: candidate) =
          (Envir.norm_type (env_at g) operand_type,
           open_copy_at g |> Option.map (fn (k, T) =>
             "if " ^ line_of_term lines_ctxt (nth copies_written k) ^ " :: " ^
               string_of_type lines_ctxt {sorts = true} (Term.map_atyps (fn TVar _ => dummyT | U => U) T)));
        (*The text of a candidate that the user is asked to copy, and whether it reads back: the
          first one that reads back as the candidate at the occurrence (12.1), else the stock one, as
          where an inner binder hides a variable of the structure.  Tried after the stock one: with
          the types written in the structure; with the constants by their names; in zone D's
          notation, with the structure written also where a mark of the statement provides it.  Not
          checked in a reading that only asks for types, which the check itself is, and where the
          structure has a placeholder.*)
        fun text_to_copy (g: candidate) =
          (case (occurrence, unifier thy (tau, pattern_of g)) of
            (SOME (binders, cs), SOME (env, _)) =>
              if Type_Fit.get ctxt orelse exists (Term.exists_subterm is_placeholder) cs
              then (text g, true)
              else
                let
                  val typ = Envir.norm_type env o base_sorts;
                  val (xs, ctxt1) = occurrence_context lines_ctxt (map (apsnd typ) binders);
                  val t =
                    apply (map (fn c => Term.subst_bounds (rev xs, Term.map_types typ c)) cs)
                      (at_type thy g (typ tau));
                  val ctxt2 = Variable.declare_term t ctxt1;
                  fun reading print =
                    let val s = print ()
                    in if reads_back ctxt2 operand_type t s then SOME s else NONE end;
                in
                  (case
                    get_first reading
                     [fn () => text g,
                      fn () => stock_text ctxt2 copies_written g,
                      fn () =>
                        line_of_term ctxt2 (constants_by_name ctxt2 (apply copies_written (#term g))),
                      fn () => line_of_term (Statement_Sources.put (SOME (Read [])) ctxt2) t]
                   of
                    SOME s => (s, true)
                  | NONE => (text g, false))
                end
          | _ => (text g, true));
        val argTs = take operands (drop copies (binder_types tau));
        (*the operands share one type that is not determined*)
        val shared =
          operands > 0 andalso forall (fn T => T = hd argTs) argTs andalso
          exists_subtype is_TVar (hd argTs);
        (*a name with a wrapped candidate takes the lines of a symbol: its lines show the type of
          the concept fact at a position that asks bool, which is no type of the name (5.10)*)
        val hint =
          if not symbol andalso not (exists (is_some o #wrapped) rest) then
            "Please annotate " ^ quote key ^ " with its type"
          else if operands = 0 then "Please annotate it with its type"
          else if shared andalso operands = 1 then "Please annotate the operand with its type"
          else if shared then "Please annotate an operand with its type"
          else "Please annotate its operands";
      in
        if copy_open orelse wrapped_apart then
          let
            val to_copy = map (fn g => (g, text_to_copy g)) rest;
            (*where wrapped candidates are apart, no type written on an operand decides between
              them (5.10): the last line only asks to copy*)
            val unreadable = if wrapped_apart then [] else map #1 (filter_out (#2 o #2) to_copy);
            val request =
              if null unreadable then "Please write one of the above terms"
              else
                let val (k, _) = the (get_first open_copy_at (unreadable @ rest)) in
                  "Please annotate " ^ quote (line_of_term lines_ctxt (nth copies_written k)) ^
                    Position.here (nth (copy_positions ()) k) ^ " with its type"
                end;
          in
            cat_lines ((what ^ quote written ^ here) ::
              candidate_lines lines_ctxt at_occurrence to_copy @ [request])
          end
        else
          cat_lines ((what ^ quote written ^ here) ::
            lines (of_operands thy copy_types) rest @ [hint])
      end
  end;



(** declarations: one symbol or short name, one meaning on one type (6.16) **)



(*the concepts above a concept on its major chain, nearest first*)
fun ancestors thy name =
  (case #parent (Concept_Type.the_info thy name) of
    SOME (_, p) => p :: ancestors thy p
  | NONE => []);


(*the term that a key is bound to, for a refusal: a constant as Concept_Package.printed_const
  prints it*)
fun bound_text ctxt t =
  (case head_of t of
    Const (d, _) => Concept_Package.printed_const ctxt d
  | u => Syntax.string_of_term ctxt u);

(*A binding that a command writes for the concept c: refused where it would give a key a second
  meaning on c's type, and for a name that c has declared in this theory.  Not refused: c binds
  again a symbol that it bound, or a name that it bound in another theory (the newer one
  supersedes); a concept that owns its type binds again what comes from a type above.*)
fun check_binding thy {concept = c, key, term} =
  let
    val ctxt = Proof_Context.init_global thy;
    val symbol = is_symbol_key key;
    val name_of = Long_Name.base_name;
    fun refuse (t, d) middle =
      error (cat_lines
        ([(if symbol then "The notation " ^ quote (written_key thy key) else "The name " ^ quote key) ^
          " is already bound to " ^ quote (bound_text ctxt t) ^ " in concept " ^ quote (name_of d)] @
         middle @
         [if symbol then "Please use a different symbol" else "Please use a different name"]));
    val term = normal_entry thy c term;
    val P = fastype_of term;
    val owner = owner_of thy c;
    val S = structure_of thy c;

    (*a name that c has declared in this theory already (6.11); a symbol may be bound again*)
    val _ =
      if symbol then ()
      else
        (case AList.lookup (op =) (these (Symtab.lookup (Own_Entries.get thy) c)) (key, NONE) of
          SOME versions =>
            (case Superseding.declared_in thy versions of
              ({term = t, ...}: own) :: _ => refuse (t, c) []
            | [] => ())
        | NONE => ());

    (*what a concept that shares its type has already*)
    val _ =
      if c = owner then ()
      else
        table thy c
        |> filter (fn e => #key e = key andalso #category e <> Own andalso rebinds thy symbol (#term e) term)
        |> (fn [] => ()
             | e :: _ =>
                refuse (#term e, #concept e)
                  ["Concept " ^ quote (name_of c) ^ " inherits this " ^
                    (if symbol then "notation and cannot bind it to another term" ^
                      (if strict_instance thy (all_schematic P, all_schematic (#pattern e))
                       then ", not even at the type " ^ quote (string_of_type ctxt {sorts = false} P)
                       else "")
                     else "name and cannot define it again")]);

    (*what another concept has declared itself: a refinement that would get this entry too, by
      any route (invariant 1 from the other side, marks plan 6.4 item 3); one on the same type
      (invariant 2), the two compared as functions of their structures, whatever the names of
      their type arguments*)
    val thy_with = declare_own {concept = c, key = key, term = term} thy;
    fun shape S t = all_schematic (if symbol then fastype_of S --> fastype_of t else fastype_of S);
    val _ =
      Symtab.keys (Own_Entries.get thy)
      |> filter (fn d => d <> c andalso not (member (op =) (ancestors thy c) d))
      |> List.app (fn d =>
          (case own_entries thy d |> filter (fn e => #key e = key) of
            [] => ()
          | own =>
              let
                val O = owner_of thy d;
                (*what d gets from c: the sources that say another structure fill only keys (name
                  and pattern) that d has not declared (3.3 item 3); those that say its own
                  structure come on every key*)
                fun says_own_structure Major = true
                  | says_own_structure Edge = true
                  | says_own_structure _ = false;
                val undeclared = lacking_key (map (fn {key, term, ...}: own => (key, fastype_of term)) own);
                val got =
                  if O = d then []
                  else
                    inherited thy_with d
                    |> filter (fn e => #key e = key andalso #concept e = c andalso
                        (says_own_structure (#category e) orelse undeclared e));
              in
                (case get_first (fn t => find_first (fn e => rebinds thy symbol (#term t) (#term e)) own) got of
                  SOME e =>
                    refuse (#term e, d)
                      ["Concept " ^ quote (name_of d) ^ " inherits from " ^ quote (name_of c) ^
                        " and would then have two meanings for it"]
                | NONE =>
                    if O <> owner orelse member (op =) (ancestors thy d) c then ()
                    else
                      (case
                        own |> find_first (fn e =>
                          is_some (unifier thy (shape S term, shape (structure_of thy d) (#term e))) andalso
                          not (Term.aconv_untyped (term, #term e)))
                      of
                        NONE => ()
                      | SOME e =>
                          refuse (#term e, d)
                            ["Concept " ^ quote (name_of c) ^ " has the same type " ^
                              quote (string_of_type ctxt {sorts = false} (fastype_of S)) ^
                              " and cannot bind it to another term"]))
              end));
  in () end;



(*u applied to its arguments: the position constraint stays around it; an abstraction is applied
  at once.  A TYPE argument types its binder first, as Envir.expand_atom.*)
fun place_applied wrap u args =
  let
    fun type_argument a =
      (case strip_position a of
        Const ("_type_constraint_", Type ("fun", [Type ("itself", [T]), _])) $
            Const (\<^const_name>\<open>Pure.type\<close>, _) =>
          if Concept_Type.has_dummy T then NONE else SOME T
      | _ => NONE);
    (*the parameters of the leading binders that TYPE arguments give types*)
    fun typed (Abs (_, Type ("itself", [p as TVar (xi, _)]), b)) (a :: args') =
          (case type_argument a of
            SOME T => if Type_Infer.is_paramT p then (xi, T) :: typed b args' else typed b args'
          | NONE => typed b args')
      | typed (Abs (_, _, b)) (_ :: args') = typed b args'
      | typed _ _ = [];
  in
    (case u of
      Abs _ => wrap (Term.betapplys (Term.subst_TVars (typed u args) u, args))
    | _ => Term.list_comb (wrap u, args))
  end;

(*Contract the entry before substituting any part of the written structure.*)
fun place wrap t copies =
  place_applied wrap (Term.betapplys (Envir.eta_contract t, copies));

(* structure terms as propositions (6.11) *)

(*The positions that ask bool (5.10), the one test of the walks of reading and printing, of
  place_asks_bool (marks) and of expand_propositions (long names).  asked: the type that a
  position asks, by the head's own type (7.2), as a thunk.*)
val asks_nothing: unit -> typ option = K NONE;
fun asks_bool (asked: unit -> typ option) = asked () = SOME HOLogic.boolT;

(*the body of an abstraction not applied, at a position that asks A => T: it asks T*)
fun body_asks asked () =
  (case asked () of
    SOME (Type ("fun", [_, T])) => SOME T
  | _ => NONE);

(*t through applications and written types, the constraints that is_position refuses (5.10): the
  application inside the innermost written type, and the rest of the spine from the inside
  outwards, each written type with the operands applied outside it*)
fun strip_written_types t =
  let
    fun strip (u, spine) =
      (case strip_comb u of
        (c as Const ("_type_constraint_", _), v :: args) =>
          if is_position c then (u, spine) else strip (v, (c, args) :: spine)
      | _ => (u, spine));
  in strip (t, []) end;

(*t inside the rest of a spine, as strip_written_types gives it*)
fun put_written_types spine t =
  fold (fn (c, args) => fn u => Term.list_comb (c $ u, args)) spine t;

(*the head of e at a position that asks bool, through written types (5.10): what
  dest_trigger_comb gives for the trigger with the operands inside the innermost written type, and
  the rest of the spine (strip_written_types).  A constraint directly around the trigger that is
  no position is a written type.*)
fun dest_typed_trigger_comb e =
  let val (u, spine) = strip_written_types e
  in Option.map (rpair spine) (dest_trigger_comb u) end;

(*what each of the arguments of head asks, outer what their application asks; own h i: the type
  asked at argument i of the head h.  The term that a constraint constrains alone asks what the
  constraint asks; the constraint around it is the head of the arguments after it, except around
  a trigger, through written types: a trigger has no own type, its operands ask nothing.*)
fun asked_types own outer head args =
  let fun of_head h = map_index (fn (i, _) => fn () => own h i) in
    (case (head, args) of
      (Const ("_type_constraint_", _), u :: rest) =>
        (if null rest then outer else asks_nothing) ::
          (if is_some (dest_typed_trigger_comb u) then map (K asks_nothing) rest
           else of_head (head $ u) rest)
    | _ => of_head head args)
  end;

(*the concept of the structure u, a term or a pre-term, where it is an instance or a view applied
  to all its arguments: by its head alone, under any constraint, a written type included (5.10)*)
fun concept_of_application thy u =
  let
    fun at_head (Const ("_type_constraint_", _) $ t) n = at_head t n
      | at_head (t $ _) n = at_head t (n + 1)
      | at_head (Const (c, _)) n =
          Concept_Instance.concept_of_constant thy c
          |> Option.mapPartial (fn C =>
              if n = length (binder_types (Sign.the_const_type thy c)) then SOME C else NONE)
      | at_head _ _ = NONE;
  in at_head u 0 end;

(*The term of a candidate at a position that asks bool, after n copies and m arguments, where it
  gives an instance or a view applied to all its arguments: as the concept C of that structure,
  C (t as), with C (6.11 step 2)*)
fun wrapped_term thy n m term =
  let
    val T = fastype_of term;
    val Ts = binder_types T;
  in
    (*an instance or a view applied to all its arguments is a structure, of a concept's type*)
    if length Ts <> n + m orelse is_none (Concept_Type.owner_of_type thy (body_type T))
    then NONE
    else
      let
        val (copyTs, argTs) = chop n Ts;
        (*plain names, which candidate lines print and the user may write (12.1), named apart
          from the frees of term, which Term.lambda would abstract too*)
        val (ys, xs) =
          chop n (map Free (Term.variant_bounds term
            (map_index (fn (i, U) => ("y" ^ string_of_int i, U)) copyTs @
             map_index (fn (i, U) => ("x" ^ string_of_int i, U)) argTs)));
        val u = Envir.beta_norm (Term.list_comb (term, ys @ xs));
      in
        concept_of_application thy u |> Option.map (fn C =>
          (fold_rev Term.lambda (ys @ xs) (Const (C, body_type T --> HOLogic.boolT) $ u), C))
      end
  end;

(*a candidate at a position that asks bool, its term wrapped by wrap (wrapped_term); it keeps
  what it was, to be placed as without this step and wrapped in C*)
fun prop_candidate wrap (cand as {term, ...}: candidate) =
  (case wrap term of
    SOME (t, C) => with_term t (SOME (term, C)) cand
  | NONE => cand);

(*cand, not wrapped, at the written types of spine (5.10): each unified with cand's type after the
  n copies and the operands inside it, k inside the innermost; NONE where one does not fit*)
fun at_written_types ctxt n k spine =
  let
    val thy = Proof_Context.theory_of ctxt;
    (*checked, a written "_" schematic, not an inference parameter*)
    fun checked W =
      checked_type ctxt W |> Option.map (fn U => schematic_parameters (Term.maxidx_of_typ U + 1) U);
    val written =
      #1 (fold_map (fn (c, args) => fn i =>
        ((checked (domain_type (fastype_of c)), n + i), i + length args)) spine k);
    (*cand's whole type against j new variables, then U apart from the term*)
    fun fit (SOME U, j) (SOME (cand as {term, wrapped, ...}: candidate)) =
          let
            val U' = Logic.incr_tvar (Term.maxidx_of_term term + 1) U;
            val idx = Int.max (Term.maxidx_of_term term, Term.maxidx_of_typ U') + 1;
            val Xs = map (fn l => TVar (("'x", idx + l), [])) (0 upto j - 1);
          in
            unifier thy (fastype_of term, Xs ---> U') |> Option.map (fn (env, _) =>
              with_term (Term.map_types (Envir.norm_type env) term) wrapped cand)
          end
      | fit _ _ = NONE;
  in fn cand => fold fit written (SOME cand) end;

(*the candidates at a position that asks bool (5.10), after n copies, k operands inside the
  written types of spine: those that fit the written types, each wrapped over all operands where
  it gives an instance or a view*)
fun bool_candidates ctxt n k spine cands =
  map_filter (at_written_types ctxt n k spine) cands
  |> map (prop_candidate
    (wrapped_term (Proof_Context.theory_of ctxt) n (k + length (maps #2 spine))));

(*The concepts C such that a structure term, read but not as a proposition, reads as C e at a
  position that asks bool (6.11 step 2): that of each candidate of the placeholder at its head that
  fits the written types around it (5.10), with all the operands applied to it, or its own.*)
fun proposition_concepts ctxt placeholders e =
  let
    val thy = Proof_Context.theory_of ctxt;
    val (u, spine) = strip_written_types e;
  in
    (case strip_comb (Type.strip_constraints u) of
      (Var (xi, _), args) =>
        (case Vartab.lookup placeholders xi of
          SOME ({candidates, copies, ...}: placeholder) =>
            bool_candidates ctxt copies (length args - copies) spine candidates
            |> map_filter (Option.map #2 o #wrapped)
            |> distinct (op =)
        | NONE => [])
    | _ => the_list (concept_of_application thy e))
  end;

(*a trigger in the implicit form at the head of a whole statement, through written types (5.10),
  matched as reading matches it: its key and body, and the operands of the whole statement in
  writing order, those inside the written types and outside them*)
fun implicit_trigger e =
  (case dest_typed_trigger_comb e of
    SOME ((_, (key, body), args), spine) =>
      (case form_of_body body of
        Implicit_Form => SOME (key, body, args @ maps #2 spine)
      | _ => NONE)
  | NONE => NONE);

(*a candidate without the step of prop_candidate; t, read by it, with that step*)
fun original ({term, wrapped, ...}: candidate) = the_default term (Option.map #1 wrapped);
fun in_concept ({wrapped, ...}: candidate) t =
  (case wrapped of SOME (_, C) => Const (C, dummyT) $ t | NONE => t);

(*5.3 (d): count the supplied binders, not occurrences of the actual values. After the
  leading abstractions, further arguments are used once by application.*)
fun uses_once skip n t =
  let
    fun count depth (Bound i) = if i = depth then 1 else 0
      | count depth (Abs (_, _, b)) = count (depth + 1) b
      | count depth (u $ v) = count depth u + count depth v
      | count _ _ = 0;
    fun check _ 0 _ = true
      | check 0 k (Abs (_, _, b)) = count 0 b = 1 andalso check 0 (k - 1) b
      | check i k (Abs (_, _, b)) = check (i - 1) k b
      | check _ _ _ = true;
  in check skip n t end;

(*5.3 (d): the candidates of an occurrence as one, where they are one typed term*)
fun as_one ([]: candidate list) = []
  | as_one (cands as cand :: rest) =
      if forall (fn g => #term g aconv #term cand) rest then [cand] else cands;

(*5.3 (d), in reading and printing (8.4): ones, the candidates by as_one, are one term t, which
  uses once the n operands (after skip copies) and a structure written, over which t is closed and
  which it does not take apart (split)*)
fun on_the_spot form split skip n ones t =
  (case (ones, form) of
    ([_], Explicit_Form _) => not split andalso uses_once 0 (1 + n) t
  | ([_], _) => uses_once skip n t
  | _ => false);

(*what an occurrence reads as once a candidate is chosen, its type variables parameters, the new
  ones from index i*)
fun emit wrap cand i copies args =
  in_concept cand
    (place wrap (Term.map_types (parameters i) (original cand)) copies args);



(** reading: the term check at stage ~200 **)

(*the reports of the markup of x on each of the positions*)
fun reports_at ps markup x =
  let
    val reports = Unsynchronized.ref ([]: Position.report_text list);
    val _ = Term_Position.store_reports reports ps markup x;
  in ! reports end;

(*the entity of the constant at the head of what an occurrence is read as, on each of its
  positions; for Isabelle's own reading of a name, what Isabelle reports there*)
fun reports_of_reading ctxt (ps: Term_Position.T list) key (cand as {concept, ...}: candidate) =
  if null ps then []
  else if is_none concept andalso not (is_symbol_key key) then
    map (rpair "")
      (#2 (Proof_Context.check_const {proper = true, strict = false} ctxt (key, map #pos ps)))
  else
    (case head_of (Term.strip_abs_body (original cand)) of
      Const (c, _) => reports_at ps (Syntax_Phases.markup_const ctxt) c
    | _ => []);

(*a name read as a variable: what Isabelle reports for a free variable, on each position*)
fun reports_of_variable ctxt (ps: Term_Position.T list) x =
  reports_at ps (Syntax_Phases.markup_free ctxt) x;


(* errors *)

(*no candidate at all.  In an assumption of class 4 checked alone, where a candidate of class 4
  written after it provides the key, that one is the structure to write (H1.2)*)
fun no_candidate ctxt ps key =
  (case Reading_Header.get ctxt of
    SOME {statement = Alone_Check {fact, pos, later}, ...} =>
      find_first (fn (C, _) => provides ctxt C key) (Lazy.force later)
      |> Option.map (fn (C, K) => (as_written fact, pos, Const (C, dummyT) $ K))
  | _ => NONE)
  |> (fn SOME (fact, pos, C_K) => error (resolved_later_text ctxt ps key fact pos C_K)
       | NONE =>
          error (unresolved ctxt ps key Implicit_Form
            ("no implicit structure here provides it\nPlease write " ^
              quote (written_key_with (Proof_Context.theory_of ctxt) (Explicit_Form "the structure") key) ^
              " to say which structure is meant")));

(*k\<^sub>\<emptyset> where the template displaced no constant; only symbols, as a name's is read as CONST*)
fun no_original ctxt ps key =
  error (unresolved ctxt ps key Emptyset_Index
    (quote (written_key (Proof_Context.theory_of ctxt) key) ^ " has no meaning without a structure"));


(* written structures: k\<^bsub>r\<^esub> (6.4 first step (c), 6.3.9, R1, R2) *)





fun cannot_resolve ctxt ps key r reason = error (unresolved ctxt ps key (Explicit_Form r) reason);

(* marks of implicit structures (marks plan 3, 7.1, 7.2) *)

(*the concept that a written type names: the type name of a concept, also the abbreviation that
  is the type of a refinement; else the owner of the type after Isabelle's abbreviations
  (marks plan 3.1).  A parsed type has the sorts of written text, which are reset first.*)
fun concept_of_written_type ctxt (T as Type (c, _)) =
      if is_some (Concept_Type.get_info (Proof_Context.theory_of ctxt) c) then SOME c
      else
        Concept_View_Step.owner ctxt (Term.strip_sortsT T)
  | concept_of_written_type _ _ = NONE;

datatype mark_kind = Mark | Bracket | Annotation;

fun mark_kind c =
  if c = Proof_Context.implicit_structureN then SOME Mark
  else if c = Proof_Context.implicit_structure_scopeN then SOME Bracket
  else if c = Proof_Context.implicit_structure_annotationN then SOME Annotation
  else NONE;

(*a mark constant applied to its arguments: its kind, the positions on its head, the head as it
  stands, and the arguments*)
type mark_node = {kind: mark_kind, positions: Term_Position.T list, head: term, args: term list};

fun dest_mark ctxt t : mark_node option =
  let
    fun head (Const ("_type_constraint_", T) $ u) =
          Option.map (fn (kind, ps) => (kind, positions_of ctxt T @ ps)) (head u)
      | head (Const (c, _)) = Option.map (rpair []) (mark_kind c)
      | head _ = NONE;
    fun dest u args =
      (case head u of
        SOME (kind, ps) => SOME {kind = kind, positions = ps, head = u, args = args}
      | NONE => (case u of f $ a => dest f (a :: args) | _ => NONE));
  in dest t [] end;

(*a concept fact C K: the concept and K*)
fun concept_fact thy a =
  (case strip_position a of
    h $ K =>
      (case strip_position h of
        Const (c, _) => if is_some (Concept_Type.get_info thy c) then SOME (c, K) else NONE
      | _ => NONE)
  | _ => NONE);

(*a term as written, for messages: its inference parameters printed as _*)
fun written_term t =
  Term.map_types (Term.map_atyps (fn U => if Type_Infer.is_paramT U then dummyT else U)) (as_written t);

fun written_text ctxt t = Syntax.string_of_term ctxt (written_term t);

(*A structure written with its type, "K" :: "T": the concept of T.  Here and below, named gives a
  term as messages show it: its bound variables by their names.*)
fun structure_concept ctxt named ps a =
  (case strip_position a of
    Const ("_type_constraint_", Type ("fun", [T, _])) $ K =>
      (case concept_of_written_type ctxt T of
        SOME c => c
      | NONE =>
          error ("The structure " ^ quote (written_text ctxt (named K)) ^ here ps ^
            " must have a concept type, but its type is " ^ quote (Syntax.string_of_typ ctxt T)))
  | K =>
      error ("The structure " ^ quote (written_text ctxt (named K)) ^ here ps ^
        " must be annotated with a concept type"));

(*the sentence of 12.4 for a mark written where it is not accepted: the structure, quoted with its
  position, and the keyword as written*)
fun marked_in written keyword =
  "Marking " ^ written ^ " as an implicit structure is not allowed in " ^ quote keyword;

(*the command whose text is being read: its keyword; none inside an attribute*)
fun command_name () =
  Position.label_of (Position.thread_data ())
  |> Option.mapPartial (try (unprefix (Markup.commandN ^ ".")));

(*(structure) on the variable x at pos (12.4): without a type; on the type T, which is no
  concept type, an obsolete usage (2.11)*)
fun marked_variable x pos =
  "variable " ^ quote x ^ " marked with " ^ quote "(structure)" ^ Position.here pos;

fun unannotated_text x pos = "The " ^ marked_variable x pos ^ " must be annotated with its type";

fun structure_type_text ctxt is_error x pos T =
  obsolete_text is_error (marked_variable x pos)
    ("have a concept type, but its type is " ^ quote (Syntax.string_of_typ ctxt T));

(*(structure) on a variable of a "for" of the header, read as in a block (12.4), refused before
  the variables are fixed; keyword: as the user wrote it*)
fun refuse_structure_in_for ctxt keyword =
  List.app (fn (b, raw_T, mx as Structure _) =>
      let
        val x = Binding.name_of b;
        val pos = Mixfix.pos_of mx;
        (*"_" is no written type*)
        val written =
          Option.map (Syntax.read_typ ctxt) raw_T
          |> Option.mapPartial (fn T => if T = dummyT then NONE else SOME T);
      in
        (case written of
          NONE => error (unannotated_text x pos)
        | SOME T =>
            if is_some (concept_of_written_type ctxt T) then
              error (marked_in (quote x ^ Position.here pos) keyword)
            else error (structure_type_text ctxt true x pos T))
      end
    | _ => ());

(*\<index> on a variable of a "for" of the header, refused as in a block (2.11) before the
  variables are fixed*)
fun refuse_index_in_for ctxt =
  List.app (fn (b, _, mx) =>
    let val x = Binding.name_of b
    in if writes_index ctxt x mx then error (index_annotation_text true x mx) else () end);

(*where a block's structure is (section 1): in the block of a concept, in the context of an
  instance, in a header being read*)
fun in_block ctxt =
  is_some (Reading_Header.get ctxt) orelse Concept_Package.place_of ctxt <> Concept_Package.Outside;

(*the name that a new annotation is written for: a constant by its base name, a fixed variable
  by its external name*)
fun annotated_name ctxt x =
  (case try Lexicon.unmark_const x of
    SOME c => Long_Name.base_name c
  | NONE => Proof_Context.extern_fixed ctxt x);

fun has_index_argument (Syntax_Ext.XProd (_, xsymbs, _, _)) =
  exists (fn Syntax_Ext.Argument ("index", _) => true | _ => false) xsymbs;

(*The answer to Pure's New_Mixfix (2.11): (structure) on a variable of no concept type, \<index>
  in an annotation, an argument of type index in a syntax declaration.  Outside a block in flex
  mode the warning, whatever the context's visibility; else the error.  (structure) without a type
  is an error everywhere; on a concept type it comes here only where no command took it as a mark,
  and is refused (4.6, 12.4), with the command's name where a command's reading refuses marks.
  An annotation without a position is not reported: Isabelle has read it once and removed its
  position, or ML made it.*)
fun check_obsolete_usage ctxt decls =
  let
    val is_error = in_block ctxt orelse Config.get ctxt Concept_Package.strict_mode;
    fun report text = if is_error then error (text true) else warning (text false);
    (*an argument of type index needs the declared type; its productions without Pure's reports,
      none where they fail, which Pure itself reports*)
    fun index_argument decl =
      (case try (Mixfix.syn_ext_consts (Context_Position.set_visible false ctxt) []) [decl] of
        SOME (Syntax_Ext.Syn_Ext {xprods, ...}) => exists has_index_argument xprods
      | NONE => false);
    fun check (decl as (x, T, mx)) =
      let
        val pos = Mixfix.pos_of mx;
        (*the texts quote the name as the user wrote it; x serves the logic*)
        val name = annotated_name ctxt x;
      in
        if pos = Position.none then ()
        else
          (case mx of
            Structure _ =>
              (*a constant comes marked (consts, notation), and Pure refuses (structure) on it; a
                specification's head and a syntax constant come unmarked, are taken as variables
                here, and Pure refuses them after this report*)
              if Lexicon.is_marked_entity x then ()
              else if T = dummyT then error (unannotated_text name pos)
              else if is_some (concept_of_written_type ctxt T) then
                (case (Proof_Context.marks_refused ctxt, command_name ()) of
                  (true, SOME command) =>
                    error (marked_in (quote name ^ Position.here pos) command)
                | _ =>
                    error ("Marking " ^ quote name ^ Position.here pos ^
                      " as an implicit structure is unsupported here"))
              else report (fn e => structure_type_text ctxt e name pos T)
          | _ =>
              if writes_index ctxt x mx then
                report (fn e => index_annotation_text e name mx)
              else if index_argument decl then
                report (fn e => index_argument_text e name mx)
              else ())
      end;
  in List.app check decls end;

(*a marked term C K, and the term t of t \<lbrakk>structure: C K\<rbrakk>: the concept fact, else the error*)
fun marked_fact ctxt named ps a =
  (case concept_fact (Proof_Context.theory_of ctxt) a of
    SOME fact => fact
  | NONE =>
      error ("The term " ^ quote (written_text ctxt (named a)) ^ here ps ^
        " marked as an implicit structure must be a concept fact"));

fun annotation_fact ctxt named ps a =
  (case concept_fact (Proof_Context.theory_of ctxt) a of
    SOME fact => fact
  | NONE =>
      error ("The term " ^ quote (written_text ctxt (named a)) ^ " written in " ^
        quote "\<lbrakk>structure: \<dots>\<rbrakk>" ^ here ps ^ " must be a concept fact"));

fun without_type a =
  (case strip_position a of Const ("_type_constraint_", _) $ K => K | K => K);

fun mark_arity Mark = 1
  | mark_arity _ = 2;

(*a mark constant applied to exactly its own arguments*)
fun exact_mark ctxt t =
  (case dest_mark ctxt t of
    SOME (m as {kind, args, ...}) => if length args = mark_arity kind then SOME m else NONE
  | NONE => NONE);

val has_mark = Term.exists_Const (fn (c, _) => is_some (mark_kind c));
val has_trigger = Term.exists_Const (fn (c, _) => c = trigger_head);


(* what is expanded as written *)

(*Each head h of pre-terms that expansion gives a term u for, replaced by u, applied to the
  arguments of h, and expanded again.  expansion is told whether h is in a written structure:
  the structure argument of a mark, the payload of a trigger.  The position constraints of h
  stay, around the result or the application.*)
fun expand_heads expansion =
  let
    (*u with the position constraints of the head h around it*)
    fun rewrap (c $ h) u = if is_position c then c $ rewrap h u else u
      | rewrap _ u = u;
    (*the head with its position constraints, and the arguments*)
    fun dest_app (t as c $ u) args = if is_position c then (t, args) else dest_app c (u :: args)
      | dest_app t args = (t, args);
    (*the argument of the constant c that is a written structure*)
    fun written c =
      if c = trigger_head then SOME 0
      else Option.map (fn kind => mark_arity kind - 1) (mark_kind c);
    fun expand inside t =
      let
        val (h, args) = dest_app t [];
        val head = strip_position h;
        val i = (case head of Const (c, _) => written c | _ => NONE);
        val args' = map_index (fn (j, a) => expand (inside orelse i = SOME j) a) args;
      in
        (case expansion inside head of
          SOME u => expand inside (place_applied (rewrap h) u args')
        | NONE =>
            (case head of
              Abs (x, T, b) => Term.list_comb (rewrap h (Abs (x, T, expand inside b)), args')
            | u as _ $ _ => Term.list_comb (rewrap h (expand inside u), args')
            | _ => Term.list_comb (h, args')))
      end;
  in map (expand false) end;

(*The abbreviated constants c in pre-terms of which expands c holds, replaced by what they
  abbreviate, as declared and eta-contracted: so expanded again.  The types are left to
  inference.*)
fun expand_abbreviations expands ctxt ts =
  let
    fun rhs (Const (c, _)) =
          if expands c then
            SOME (Envir.eta_contract (Term.map_types (K dummyT)
              (#2 (Consts.the_abbreviation (Proof_Context.consts_of ctxt) c))))
          else NONE
      | rhs _ = NONE;
  in if exists (Term.exists_Const (expands o #1)) ts then expand_heads (K rhs) ts else ts end;

(*The composite names expanded into their chains of views, the first action of stage -200
  (7.3): structure terms are compared as written.  A chain has views only.*)
fun expand_composite_names ctxt =
  expand_abbreviations (Concept_Type.is_composite_name (Proof_Context.theory_of ctxt)) ctxt;

(*Each variable that ctxt binds to a term, in a written structure, replaced by the term, as if
  it were written there; not in a pattern, where the variable has no type from its binding
  (Proof_Context.def_type).  The term's schematic type variables become new inference
  parameters at each occurrence, as Isabelle types each occurrence of the variable.  Applied,
  it is beta-reduced, not eta-contracted, as Variable.expand_binds.*)
fun expand_bound_variables ctxt ts =
  let
    val binds = Variable.binds_of ctxt;
    fun is_bound (Var (xi, _)) = Vartab.defined binds xi
      | is_bound _ = false;
  in
    if Vartab.is_empty binds orelse
      not (exists (fn t => has_mark t orelse has_trigger t) ts) orelse
      not (exists (Term.exists_subterm is_bound) ts)
    then ts
    else
      let
        val next = Unsynchronized.ref (next_index ts);
        fun bound true (Var (xi, _)) =
              (case (Proof_Context.def_type ctxt xi, Vartab.lookup binds xi) of
                (SOME _, SOME (_, t)) => SOME (Term.map_types (parameters (fresh_for next t)) t)
              | _ => NONE)
          | bound _ _ = NONE;
      in expand_heads bound ts end
  end;

(*The head and the arguments of the application t as the walks of 5.10 see them, each argument
  with what it asks (asked_types), asked what t asks: the term of a mark asks what the mark asks,
  its other arguments nothing.*)
fun asked_arguments ctxt own asked t =
  (case dest_mark ctxt t of
    SOME {head, args = args as _ :: _, ...} =>
      (head, map_index (fn (i, a) => (a, if i = 0 then asked else asks_nothing)) args)
  | _ =>
      let val (head, args) = strip_comb t
      in (head, args ~~ asked_types own asked head args) end);

(*e at a position that asks bool says C e where the head of e is an instance or a view written
  out, applied to all its arguments, and C the concept of that structure (5.10): it is read as if
  C e were written, under the mark after e.  Only where the batch has such a constant.*)
fun expand_propositions ctxt ts =
  let
    val thy = Proof_Context.theory_of ctxt;
    (*t asks the type of asked*)
    fun expand asked t =
      (case concept_of_application thy t of
        SOME C =>
          if asks_bool asked then Const (C, dummyT) $ Same.commit (inside asks_nothing) t
          else inside asked t
      | NONE => inside asked t)
    and inside asked t =
      (case t of
        Abs (x, T, b) => Abs (x, T, expand (body_asks asked) b)
      | _ $ _ =>
          let
            val (head, args) = asked_arguments ctxt (Concept_View_Step.asked_type ctxt) asked t;
            fun arg (a, asked') = (expand asked' a, asked');
          in
            (case Same.catch (expand asks_nothing) head of
              SOME head' => Term.list_comb (head', map (#1 o Same.commit arg) args)
            | NONE => Term.list_comb (head, map #1 (Same.map arg args)))
          end
      | _ => raise Same.SAME);
    fun instance_or_view (c, _) = is_some (Concept_Instance.concept_of_constant thy c);
  in
    if exists (Term.exists_Const instance_or_view) ts
    then map (Same.commit (expand asks_nothing)) ts else ts
  end;

(*what stage -200 expands first, as written: the composite names; in written structures, the
  variables bound to terms, so that a structure reads as with their terms written out; the
  propositions that are structures*)
fun expand_written ctxt =
  expand_composite_names ctxt #> expand_bound_variables ctxt #> expand_propositions ctxt;


(* places in a batch (ruling 5.3) *)

(*A place in a term of the batch.  path: by the binary structure of the term, 0 for the function
  and for a body, 1 for the argument; term i of the batch is [i].  depth: the number of binders
  above it, the abstraction of a trigger not counted.  binders: innermost first, each with its
  run.  runs: the runs entered, by the paths of their binders.  A run is a binder with the
  binders directly nested in it (marks plan 4.1): the body of each is the next one, under
  position constraints or as the only argument of a constant.  run_depth is the depth inside the
  whole run.  closure: the run of the closure that a command puts around a clause, which the term
  is in.*)
type binder = {name: string, typ: typ, run: int list, run_depth: int};
type place =
 {path: int list, depth: int, binders: binder list, runs: (int list * (int list * int)) list,
  closure: int list option};

fun map_path f ({path, depth, binders, runs, closure}: place) : place =
  {path = f path, depth = depth, binders = binders, runs = runs, closure = closure};

val fun_place = map_path (fn p => p @ [0]);
val arg_place = map_path (fn p => p @ [1]);

(*argument k, from 1, of a head applied to n arguments*)
fun comb_place place n k = arg_place (funpow (n - k) fun_place place);

(*the written structure of the trigger at the place*)
val payload_place = map_path (fn p => p @ [1, 0]);

(*the abstraction under the constraints u at the path p, with its path: a binder, with its
  position and the type written on it*)
fun dest_constrained_abs p (Const ("_type_constraint_", _) $ u) = dest_constrained_abs (p @ [1]) u
  | dest_constrained_abs p (t as Abs _) = SOME (p, t)
  | dest_constrained_abs _ _ = NONE;

(*a written constraint c $ u is on a binder: u is an abstraction under constraints*)
fun on_abstraction u = is_some (dest_constrained_abs [] u);

(*the paths of the binders of the run that starts at the abstraction at the path p; a binder
  under constraints (its position, a written type) is in it as well (4.3); in the run of the
  closure that a command puts around a clause (closure) only the binders without constraints
  are, so a binder written in the clause is never in it*)
fun run_paths closure p (Abs (_, _, b)) =
      let
        fun next q (c $ u) =
              if is_position c then next (q @ [1]) u
              else
                (case strip_position c of
                  Const (h, _) =>
                    if not (on_abstraction u) orelse closure andalso (case u of Abs _ => false | _ => true) orelse
                      h = trigger_head orelse is_some (mark_kind h)
                    then [] else next (q @ [1]) u
                | _ => [])
          | next q (t as Abs _) = run_paths closure q t
          | next _ _ = [];
      in p :: next (p @ [0]) b end
  | run_paths _ _ _ = [];

(*the place of the term t, number i of the batch, with the run of the closure that a command puts
  around a clause known: Pure's quantifiers at its top without constraints but the type of the
  proposition (a binder written in the text has a position constraint, also where the text is
  read without positions)*)
fun term_place i t : place =
  let
    fun top q (c $ u) =
          (case (c, u) of
            (Const ("_type_constraint_", _), _) => if is_position c then NONE else top (q @ [1]) u
          | (Const ("Pure.all", _), Abs _) => SOME (q @ [1], u)
          | _ => NONE)
      | top _ _ = NONE;
    val closure = top [i] t;
    val runs =
      (case closure of
        SOME (p, u) => let val paths = run_paths true p u in map (rpair (p, length paths)) paths end
      | NONE => []);
  in {path = [i], depth = 0, binders = [], runs = runs, closure = Option.map #1 closure} end;

(*the place of the body of the abstraction t at the place*)
fun body_place ({path, depth, binders, runs, closure}: place) (t as Abs (x, T, _)) : place =
      let
        val (run, runs') =
          (case AList.lookup (op =) runs path of
            SOME run => (run, runs)
          | NONE =>
              let
                val paths = run_paths false path t;
                val run = (path, depth + length paths);
              in (run, map (rpair run) paths @ runs) end);
      in
        {path = path @ [0], depth = depth + 1,
         binders = {name = x, typ = T, run = #1 run, run_depth = #2 run} :: binders, runs = runs',
         closure = closure}
      end
  | body_place _ t = raise TERM ("body_place", [t]);

(*the loose bound variables of a term at the place as variables named after their binders, for
  messages*)
fun named_bounds ({binders, ...}: place) t =
  Term.subst_bounds (map (fn {name, ...} => Free (name, dummyT)) binders, t);

(*the subterm of t at the path p of a place below t asks bool (5.10), as read_text decides it*)
fun asks_bool_at ctxt t p =
  let
    fun at asked _ [] = asks_bool asked
      | at asked (Abs (_, _, b)) (0 :: q) = at (body_asks asked) b q
      | at asked (u as _ $ _) q =
          let
            val (head, args) = asked_arguments ctxt (Concept_View_Step.asked_type ctxt) asked u;
            (*the subterm reached: head applied to the arguments rest, the last first*)
            fun down [] q' = at asks_nothing head q'
              | down ((a, asked') :: _) (1 :: q') = at asked' a q'
              | down (_ :: rest) (0 :: q') = down rest q'
              | down _ _ = false;
          in down (rev args) q end
      | at _ _ _ = false;
  in at asks_nothing t p end;


(* the sources at a place (ruling 5.1) *)

(*A mark of the batch with its scope: the root of the subterm that it governs, and the depth
  there, from which the loose bound variables of its structure count; none for the whole
  statement.  bracket: of a mark of the command's bracket, its number there.  own: it is in a term
  that is a statement of its own (4.6, 4.8), and governs only that term.  path: the place of the
  mark.*)
type scope = {root: int list, depth: int};
type batch_mark =
 {source: source, scope: scope option, bracket: int option, own: bool, path: int list};

(*Whether the term of a batch at an index is a statement of its own: its marks for the whole
  statement govern only it, before those of the other terms; it is read after them and hands on
  no mark.  Proof_Context.separate_statements: each term, a clause of a command (4.8), a
  proposition of a header's clause (design 6) or the right-hand side of an abbrevs element (9.1);
  separate_terms: those at the indices, the values of an instance (4.6).  All terms share type
  inference and the placeholders.*)
structure Separate_Terms = Proof_Data (type T = int list fun init _ = []);
val separate_terms = Separate_Terms.put;
fun is_separate ctxt i =
  Proof_Context.statements_separate ctxt orelse member (op =) (Separate_Terms.get ctxt) i;

(*the terms of a batch with their indices, in the order of reading: the statements of their own
  after the others*)
fun reading_order ctxt ts =
  let val (own, others) = List.partition (is_separate ctxt o #1) (map_index I ts)
  in others @ own end;

(*block: the marks of the current proof block (level 2 of marks plan 4.1); marks: those of the
  batch, in the order read; outer: the marks of the outer statements and blocks (level 4);
  structures: those of the block (level 5)*)
type env =
 {block: source list, marks: batch_mark list, outer: source list, structures: source list};

(*the env where a reading in ctxt starts: the sources that the context carries*)
fun context_env ctxt : env =
  let val {block, outer, structures} = context_sources ctxt
  in {block = block, marks = [], outer = outer, structures = structures} end;

fun map_marks f ({block, marks, outer, structures}: env) : env =
  {block = block, marks = f marks, outer = outer, structures = structures};

(*f on the copies; the rest of a structure is closed*)
fun map_structure f ({structure_term = {term, copies}, concepts, origin}: source) : source =
  {structure_term = {term = term, copies = map (apsnd f) copies}, concepts = concepts, origin = origin};

(*whether a scope holds the place at the path: that of a whole statement holds every place*)
fun holds NONE _ = true
  | holds (SOME {root, ...}: scope option) path = is_prefix (op =) root path;

(*whether a mark at the path p0 with the scope governs the place at the path p; own: batch_mark's*)
fun governs own p0 scope p = holds scope p andalso (not own orelse hd p0 = hd p);

(*the scope of a mark of the kind at the place whose structure reads as K (an annotation's is
  its term), its structure from there, and the types in the slots of the binders above that*)
fun scope_of kind (at as {depth, binders, ...}: place) K =
  (case kind of
    Annotation =>
      let val at_t = comb_place at 2 1
      in (SOME {root = #path at_t, depth = #depth at_t}, K, map #typ binders) end
  | _ =>
      (case Term.loose_bnos K of
        [] => (NONE, K, [])
      | js =>
          let val {run, run_depth, ...} = nth binders (fold Integer.min js (hd js)) in
            (SOME {root = run, depth = run_depth}, Term.incr_boundvars (run_depth - depth) K,
              drop (depth - run_depth) (map #typ binders))
          end));

(*Marks plan 4.1, levels 1 and 3 at the place, as the batch gives them, their structures at the
  depth of the place.  Level 1: the marks that a binder written by the user limits, and the
  annotations, the inner scope first, those of one scope in writing order.  Level 3: the marks for
  the whole statement or the whole clause, as the closure of a clause gives no order (4.3): those
  of the bracket in its order; then in writing order, those in a term that is a statement of its
  own (4.6, 4.8) first.*)
fun batch_sources_at ({marks, ...}: env) ({path, depth, closure, ...}: place) =
  let
    fun at_depth ({source, scope = SOME {depth = d, ...}, ...}: batch_mark) =
          map_structure (Term.incr_boundvars (depth - d)) source
      | at_depth {source, ...} = source;
    fun by_binder ({scope = SOME {root, ...}, ...}: batch_mark) =
          if closure = SOME root then NONE else SOME (length root)
      | by_binder _ = NONE;
    val here = marks |> filter (fn {scope, own, path = p, ...} => governs own p scope path);
    val level1 =
      map_filter (fn m => Option.map (rpair m) (by_binder m)) here
      |> sort (rev_order o int_ord o apply2 #1) |> map #2;
    val (bracket, others) =
      List.partition (is_some o #bracket) (filter (is_none o by_binder) here);
    val level3 =
      sort (option_ord int_ord o apply2 #bracket) bracket @ filter #own others @ filter_out #own others;
  in {level1 = map at_depth level1, level3 = map at_depth level3} end;

(*levels 1 to 5: those of the batch (batch_sources_at); the marks of the proof block; the outer
  marks; the structures of the block*)
fun sources_at thy (env as {block, outer, structures, ...}: env) place =
  let val {level1, level3} = batch_sources_at env place in
    merge_sources thy
      (level1 @ in_level_order {block = block, outer = outer, structures = structures} level3)
  end;

(*the source of a mark of the concept c on the read structure K, at the place of the mark: its
  structure (read_mark_structure); written: the structure as written*)
fun mark_source ctxt place bound_types c K written written_type ps : source =
  let
    val pos = (case ps of {pos, ...} :: _ => pos | [] => Position.none);
    val S as {term, copies} = read_mark_structure ctxt bound_types c K written_type;
    val meaning =
      if null copies then Const (c, fastype_of term --> HOLogic.boolT) $ term
      else named_bounds place (as_written (Const (c, dummyT) $ written));
  in
    {structure_term = S, concepts = [c],
     origin = Marked [{meaning = meaning, pos = pos, consts = NONE}]}
  end;


(* the state of a reading *)

(*What the reading of a batch adds up.  next: the next free index; table: the placeholders;
  position_types: for the position of each occurrence that became a placeholder, by the inference
  parameter of its position constraint, which leaves the term, the type of the occurrence after
  its copies (5.7); reports: those of what is read on the spot, for when the whole check
  succeeds (2.2), the last first*)
type reading =
 {next: int Unsynchronized.ref,
  table: placeholder Vartab.table Unsynchronized.ref,
  position_types: typ Vartab.table Unsynchronized.ref,
  reports: (unit -> Position.report_text list) list Unsynchronized.ref};

fun start_reading next table : reading =
 {next = Unsynchronized.ref next, table = Unsynchronized.ref table,
  position_types = Unsynchronized.ref Vartab.empty, reports = Unsynchronized.ref []};


(* the inference parameters of the marks of a batch (5.5) *)

(*the type U of a structure under the views to the owner of the concept c*)
fun type_at thy c U =
  Option.map fastype_of (Concept_Type.under_views_to thy (owner_of thy c) (Free ("K", U)));

(*The source of a mark of the batch whose structure has a type with parts not known yet: those
  parts inference parameters, fresh in the batch (5.5).  The type is first unified with the
  scheme of its owner, which gives the sorts that the views of major parents need, then, under
  the views, with the scheme of the mark's concept, which may be an instance of its owner's.
  A type variable of the structure term that its type does not have stays schematic: each
  occurrence has its own (5.5).*)
fun with_parameters thy next (source as {structure_term = {term, copies}, concepts, origin}: source) =
  let val T = fastype_of term in
    (case (Term.exists_subtype is_TVar T, Concept_Type.owner_of_type thy T) of
      (true, SOME (D, _)) =>
        let
          fun scheme c i = Logic.incr_tvar i (Logic.varifyT_global (#scheme (Concept_Type.the_info thy c)));
          fun unify_with c U (env as (_, maxidx)) =
            let val S = scheme c (maxidx + 1)
            in the_default env (try (Sign.typ_unify thy (S, U)) (#1 env, Term.maxidx_of_typ S)) end;
          val env1 = unify_with D T (Vartab.empty, Term.maxidx_of_term term);
          val env2 =
            (case type_at thy (hd concepts) (Envir.norm_type (#1 env1) T) of
              SOME U => unify_with (hd concepts) U env1
            | NONE => env1);
          val norm = Envir.norm_type (#1 env2);
          val i = fresh_for next (Term.map_types norm term);
          val vars = Term.add_tvarsT (norm T) [];
          val typ =
            Term_Subst.instantiateT (TVars.make (vars ~~ map (parameters i o TVar) vars)) o norm;
        in
          {structure_term =
            {term = Term.map_types typ term, copies = map (apfst (Term.map_types typ)) copies},
           concepts = concepts, origin = origin}
        end
    | _ => source)
  end;

(*The inference parameters of the marks of the batch read so far, as fixed type variables that
  neither ts nor ctxt uses, and back: while a mark is read, the parameters of earlier marks in its
  structure stay as they are (5.5).  Not the parameters of position constraints.*)
fun fix_parameters ctxt env ts =
  let
    val params =
      fold (fn {source = {structure_term = {term, ...}, ...}, ...} => Term.add_tvars term)
        (#marks env) []
      |> filter (Type_Infer.is_param o #1);
    val names = Name.invent (fold Term.declare_tfree_names ts (Variable.names_of ctxt)) Name.aT (length params);
    val frees = map2 (fn (_, S) => fn a => (a, S)) params names;
  in
    (Term_Subst.instantiateT (TVars.make (params ~~ map TFree frees)),
     Term_Subst.instantiateT_frees (TFrees.make (frees ~~ map TVar params)))
  end;

(*f on all types of a source*)
fun map_source_types f ({structure_term = {term, copies}, concepts, origin}: source) : source =
  {structure_term = {term = Term.map_types f term, copies = map (apply2 (Term.map_types f)) copies},
   concepts = concepts,
   origin =
    (case origin of
      Marked os =>
        Marked (map (fn {meaning, pos, consts} =>
          {meaning = Term.map_types f meaning, pos = pos, consts = consts}) os)
    | Block => Block)};

(*5.5: the structure K' of a mark, as the batch has it, that is no single variable and that its
  source reads whole as one copy, or whose type has an inference parameter that the type of no
  variable copied has, is linked: the source's term stands for one more copy, after the others,
  K' constrained to the type of the term.  The candidates take that text, and the written place
  gets the same constraint (used_constraint).*)
fun link K' (source as {structure_term = {term, copies}, concepts, origin}: source) =
  let
    val T = fastype_of term;
    val (whole, parts) = List.partition (fn (v, _) => v aconv term) copies;
    val on_variables = fold (fn (v, u) => single_variable u ? Term.add_tvars v) parts [];
    val undetermined =
      exists (fn v => Type_Infer.is_param (#1 v) andalso not (member (op =) on_variables v))
        (Term.add_tvarsT T []);
  in
    if single_variable K' orelse (null whole andalso not undetermined) then source
    else
      {structure_term = {term = term, copies = parts @ [(term, Type.constraint T K')]},
       concepts = concepts, origin = origin}
  end;

(*a copy's text as messages print it: a linked one without zone D's constraint around it (link).
  A written structure whose own inference failed, one copy (R2.3), loses its outermost constraint
  too; it reaches a message only after a type error in that text.*)
fun unlinked u = if single_variable u then u else without_type u;

(*The source of a mark of the batch read at the place (mark_source), while the parameters of
  the marks in env are fixed; with inference parameters, linked (5.5); K' the structure as the
  batch has it*)
fun batch_source ctxt env next place bound_types c K' K written_type ps =
  let
    val (fix, unfix) =
      fix_parameters ctxt env (K' :: K :: map Logic.mk_type (the_list written_type @ bound_types));
  in
    mark_source ctxt place (map fix bound_types) c (Term.map_types fix K') (Term.map_types fix K)
      (Option.map fix written_type) ps
    |> with_parameters (Proof_Context.theory_of ctxt) next
    |> map_source_types unfix
    |> link K'
  end;

(*The instantiation that puts the sources of each group on one structure at one type (5.5: one
  set of parameters for a structure): the types of each two unified, one under the views to the
  owner of the other's, from the index maxidx; with the index it reaches.  Where they clash, type
  inference reports it.*)
fun structure_types thy maxidx (groups: source list list) =
  let
    fun typ ({structure_term = {term, ...}, ...}: source) = fastype_of term;
    fun written ({structure_term, ...}: source) = written_structure structure_term;
    fun under_owner_of V U =
      (case Concept_Type.owner_of_type thy V of
        SOME (D, _) => Option.map fastype_of (Concept_Type.under_views_to thy D (Free ("K", U)))
      | NONE => NONE);
    fun unify (s1, s2) env =
      if not (same_structure thy (written s1, written s2)) then env
      else
        let val (U, V) = apply2 (Envir.norm_type (#1 env) o typ) (s1, s2) in
          (case (under_owner_of V U, under_owner_of U V) of
            (SOME U', _) => the_default env (try (Sign.typ_unify thy (U', V)) env)
          | (NONE, SOME V') => the_default env (try (Sign.typ_unify thy (V', U)) env)
          | (NONE, NONE) => env)
        end;
    fun pairs sources = maps (fn (i, s) => map (pair s) (drop (i + 1) sources)) (map_index I sources);
  in fold unify (maps pairs groups) (Vartab.empty, maxidx) end;

fun maxidx_of_sources (sources: source list) =
  fold (Integer.max o Term.maxidx_of_term o #term o #structure_term) sources;

(*The terms ts of a batch and env after pass 1 of read_marks, with one set of inference
  parameters per structure term (5.5): the marks of the batch on one structure, with the sources
  that the context carries on it, at one type (structure_types); those that govern only their own
  term (own) within it, with those for all terms; those with loose bound variables only within one
  scope.*)
fun share_parameters thy ({next, position_types, ...}: reading)
    (ts, env as {block, marks, outer, structures}: env) =
  let
    val (closed, others) =
      List.partition (fn {source, ...}: batch_mark =>
        not (Term.is_open (written_structure (#structure_term source)))) marks;
    val (own, common) = List.partition #own closed;
    val per_term = if null own then [[]] else partition_eq (op = o apply2 (hd o #path)) own;
    val groups =
      (if null closed then []
       else map (fn ms => map #source (common @ ms) @ block @ outer @ structures) per_term) @
        map (map #source) (partition_eq (op = o apply2 #scope) others);
    val start = fold maxidx_of_sources groups (! next);
    val (tyenv, maxidx) = structure_types thy start groups;
    val _ = next := Int.max (! next, maxidx + 1);
    (*the type variable that unifying makes for the meet of two sorts (Type.unify) is an
      inference parameter, as with_parameters makes them*)
    val f =
      Term.map_atyps (fn U as TVar ((x, i), S) => if i > start then own_param i (x, S) else U
        | U => U) o Envir.norm_type tyenv;
    fun shared ({source, scope, bracket, own, path}: batch_mark) : batch_mark =
      {source = map_source_types f source, scope = scope, bracket = bracket, own = own, path = path};
  in
    if Vartab.is_empty tyenv then (ts, env)
    else
      (Unsynchronized.change position_types (Vartab.map (K f));
       (map (Term.map_types f) ts, map_marks (map shared) env))
  end;


(* the places of the marks of a batch *)

(*A walk over a term of the batch with the places of read_marks, in the order of the text, with
  a state: mark on a mark node, given the walk*)
fun walk_places ctxt mark =
  let
    fun app at u v s =
      let
        val (u', s1) = walk (fun_place at) u s;
        val (v', s2) = walk (arg_place at) v s1;
      in (u' $ v', s2) end
    and walk at t s =
      (case exact_mark ctxt t of
        SOME m => mark walk at m s
      | NONE =>
          (case t of
            (h as Const (c, _)) $ Abs (x, T, body) =>
              if c = trigger_head then
                (case form_of_body body of
                  Explicit_Form r =>
                    walk (payload_place at) r s
                    |>> (fn r' => h $ Abs (x, T, body_of_form T (Explicit_Form r')))
                | _ => (t, s))
              else app at h (Abs (x, T, body)) s
          | u $ v => app at u v s
          | Abs (x, T, b) => walk (body_place at t) b s |>> (fn b' => Abs (x, T, b'))
          | _ => (t, s)));
  in walk end;

(*the type that the structure of a source is constrained to where it is written: the type of its
  term where it is linked (5.5)*)
fun used_constraint ({structure_term = S as {term, ...}, ...}: source) =
  if linked S then SOME (fastype_of term) else NONE;

(*the structure argument a of a mark constrained to T: K in C K, or the structure of a bracket*)
fun constrain_structure thy T a =
  (case concept_fact thy a of
    SOME _ =>
      let
        fun on_fact (c $ u) = if is_position c then c $ on_fact u else c $ Type.constraint T u
          | on_fact t = t;
      in on_fact a end
  | NONE => Type.constraint T a);

(*A mark of the batch gets its structure constrained where used_constraint says; the step that
  inserts the views puts them outside that constraint (5.5)*)
fun constrain_used ctxt (marks: batch_mark list) its =
  let
    val thy = Proof_Context.theory_of ctxt;
    val used =
      marks |> map_filter (fn {source, path, ...} =>
        Option.map (pair path) (used_constraint source));
    fun mark walk (at: place) ({head, args, ...}: mark_node) s =
      let
        val a = List.last args;
        val a' =
          (case AList.lookup (op =) used (#path at) of
            SOME T => constrain_structure thy T a
          | NONE => a);
      in
        (case args of
          [u, _] => walk (comb_place at 2 1) u s |>> (fn u' => head $ u' $ a')
        | _ => (head $ a', s))
      end;
  in
    if null used then its
    else map (fn (i, t) => (i, #1 (walk_places ctxt mark (term_place i t) t ()))) its
  end;

(*R3: a key that no candidate reads in the structure term of a mark, at the path, with that mark's
  meaning and position for the message; unread: left as written, not read as its variable*)
type pending_key =
  {key: string, positions: Term_Position.T list, path: int list, meaning: term, pos: Position.T,
   unread: bool};

(*the structure term of a mark being read: the mark's meaning and position, for messages; the
  keys that no candidate reads, of the marks read so far (R3 is decided by the scopes as read)*)
type inside = {meaning: term, pos: Position.T, pending: pending_key list Unsynchronized.ref};

(*R3: a key in the structure term of a mark that only a mark read after it provides, whose scope
  holds it*)
fun resolved_later_error ctxt ({key, positions = ps, meaning, pos, ...}: pending_key) K =
  error (resolved_later_text ctxt ps key meaning pos K);

(*A mark for the whole statement, the read structure K' of the written K (marks plan 3.5): refused
  where the reading refuses such marks; in "context ... begin", every variable of its structure
  must be fixed, as it otherwise is not one variable of the block; so in the bracket of "notepad",
  which reads no term and checks it only where its proof begins (marks plan 3.3).  Without a
  command, nothing is refused.*)
fun check_statement_mark ctxt ps K K' =
  let
    fun written () = quote (written_text ctxt K) ^ here ps;
    fun structure_text () = "The structure " ^ written ();
    val _ =
      (case (Proof_Context.marks_refused ctxt, command_name ()) of
        (true, SOME name) => error (marked_in (written ()) name)
      | _ => ());
    val unfixed =
      if member (op =) [SOME "context", SOME "notepad"] (command_name ())
      then rev (Term.add_free_names K' []) |> filter_out (Variable.is_fixed ctxt)
      else [];
  in
    if null unfixed then ()
    else if (case strip_position K of Free _ => true | _ => false) then
      error (structure_text () ^ " is an unfixed variable, which is not allowed")
    else
      error (structure_text () ^ " contains " ^
        (if length unfixed = 1 then "an unfixed variable " else "unfixed variables ") ^
        Concept_Type.commas_and (map quote unfixed) ^ ", which is not allowed")
  end;

(*a mark t, saying the concept fact a, written in the structure term of another mark*)
fun nested_mark_error ctxt ps t a ({meaning, pos, ...}: inside) =
  let val outer = quote (line_of_term ctxt meaning) in
    error (quote (written_text ctxt t) ^ here ps ^ " cannot be written inside " ^
      outer ^ Position.here pos ^
      "\nPlease write it before " ^ outer ^ ", or annotate the term it is meant for with " ^
      quote ("\<lbrakk>structure: " ^ written_text ctxt a ^ "\<rbrakk>"))
  end;


(* reading a text *)

(*Reading a text, the term at a place (pass 2 of the ruling, 5.4): each trigger becomes what it is
  read as, or a placeholder (5.3 d), by the sources at its place in env.
  The marks of the batch are read already: a mark of the whole statement is left as it is, a
  mark whose scope a binder limits gives its concept fact, the terms of annotations and brackets
  are read.  inside: the structure term of a mark being read (pass 1); there an annotation is
  read on the spot, and another mark is an error.  The result takes the type that the term's
  place asks (5.10).*)
fun read_text ctxt (env: env) (inside: inside option)
    (reading as {next, table, position_types, reports}: reading) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val search = Search_Pattern.get ctxt;
    (*5.11 item 4: a search pattern keeps the type of a placeholder*)
    val base_sort =
      (case search of No_Search => [] | _ => the_default [] (Object_Logic.get_base_sort ctxt));

    fun fresh () = let val i = ! next in next := i + 1; i end;
    (*an index for the type variables of a term made inference parameters: above all of them*)
    val fresh_for = fresh_for next;

    fun add_reports f = Unsynchronized.change reports (cons f);

    (*a message prints the placeholders made so far as written*)
    fun message_ctxt () = Placeholders.put (! table) ctxt;

    (*the implicit form without a candidate: a name that Isabelle reads as a free variable is the
      variable that its trigger carries (2.4), else an error, which only a symbol meets; in the
      structure term of a mark the key is recorded for R3, and what is no variable stays as
      written until the marks after it are read*)
    fun without_candidate at wrap ps key body args () =
      let
        val variable = carried_variable body;
        val _ =
          (case inside of
            SOME {meaning, pos, pending, ...} =>
              Unsynchronized.change pending (cons
                {key = key, positions = ps, path = #path at, meaning = meaning, pos = pos,
                 unread = is_none variable})
          | NONE => ());
      in
        (case (variable, inside) of
          (SOME v, _) =>
            (add_reports (fn () => reports_of_variable ctxt ps key);
             Term.list_comb (wrap v, args))
        | (NONE, SOME _) => Term.list_comb (wrap (trigger key body), args)
        | (NONE, NONE) => no_candidate ctxt ps key)
      end;

    (*The placeholder applied to the copies and the operands, one spine: the position constraint
      leaves the term, its type is recorded (position_types); a written type stays around the
      copies.  The slots of the parts, the last copies, stay open until the views are inserted
      (write_parts).  form: what the placeholder records of the form written (the field form)*)
    fun new_placeholder at constraint ps key form unprovided parts copies args
        (cands: candidate list) =
      let
        val i = fresh ();
        val T =
          (case cands of
            [cand] => parameters (fresh_for (#term cand)) (pattern_of cand)
          | _ =>
              anti_unify thy base_sort (fn n => fn S => own_param i ("c" ^ string_of_int n, S))
                (map pattern_of cands));
        val ph =
         {key = key, positions = ps, operands = length args, candidates = cands,
          copies = length copies,
          copies_written = map (as_written o named_bounds at o unlinked) copies,
          copy_positions = fn () => map (first_pos (message_ctxt ())) copies,
          form = form, parts = parts, unprovided = unprovided};
        val _ = Unsynchronized.change table (Vartab.update_new ((placeholder_name, i), ph));
        val slots =
          if is_some parts then hd copies :: map (K Term.dummy) (tl copies) else copies;
        val u = Term.list_comb (Var ((placeholder_name, i), T), slots);
        val u' =
          (case constraint of
            SOME (c as Const (_, Type (_, [U, _]))) =>
              if is_position c then
                (Unsynchronized.change position_types
                  (Vartab.update (#1 (dest_TVar U), funpow (length copies) range_type T));
                 u)
              else c $ u
          | _ => u);
      in Term.list_comb (u', args) end;

    (*the occurrence at the place; payload: the place of its written structure; at_bool: the
      place asks bool; spine: there, the rest of its spine (dest_typed_trigger_comb), the operands
      read*)
    fun occurrence at payload at_bool constraint key body args spine =
      let
        val sources = sources_at thy env at;
        val wrap = (case constraint of SOME c => (fn t => c $ t) | NONE => I);
        val ps = (case constraint of SOME (Const (_, T)) => positions_of ctxt T | _ => []);
        (*at a position that asks bool, the candidates fitting the written types, wrapped (6.11
          step 2), over all operands where one is wrapped (5.10); else all, the written types put
          back*)
        fun as_asked n cands =
          let
            val fitting =
              if at_bool then bool_candidates ctxt n (length args) spine cands else [];
          in
            if exists (is_some o #wrapped) fitting then (fitting, args @ maps #2 spine, I)
            else (cands, args, put_written_types spine)
          end;
        fun resolve form unprovided parts (cands, copies) none =
          (case as_asked (length copies) cands of
            ([], _, _) => none ()
          | (cands' as cand :: _, args', around) =>
              let
                val ones = as_one cands';
                (*5.11 item 4: in a search pattern k\<^sub>\<emptyset> stays open*)
                val kept_open =
                  is_emptyset_index form andalso (case search of Search _ => true | _ => false);
                val spot =
                  not kept_open andalso
                  on_the_spot form (is_some parts) (length copies) (length args') ones
                    (original cand);
              in
                around
                  (if spot then
                    (add_reports (fn () => reports_of_reading ctxt ps key cand);
                     emit wrap cand (fresh_for (#term cand)) copies args')
                  else new_placeholder at constraint ps key form unprovided parts copies args' ones)
              end);
      in
        (case form_of_body body of
          Implicit_Form =>
            let
              val variable = is_some (carried_variable body);
              (*5.11 items 1, 2 and 5: a search pattern asks no structure in scope*)
              val cands =
                (case search of
                  No_Search => candidates ctxt true (type_own ctxt variable key) sources key
                | Search _ => (search_candidates ctxt (fresh ()) variable key, [])
                | In_Case_Pattern => (type_own ctxt variable key, []));
            in
              resolve Implicit_Form [] NONE cands
                (put_written_types spine o without_candidate at wrap ps key body args)
            end
        | Emptyset_Index =>
            resolve Emptyset_Index [] NONE (symbol_own ctxt key, []) (fn () => no_original ctxt ps key)
        | Explicit_Form r => explicit at sources resolve ps key (walk payload r))
      end

    (*The first argument is the whole written structure w (K in C K), even for an entry
      that uses only its parts. The parts that entries use are copies after it.*)
    and explicit at sources resolve ps key r =
      let
        val as_written_here = as_written o named_bounds at;
        val unknown = TVar (("'a", 0), []);
        fun recorded put by_type = Explicit_Form (as_written_here r, put, by_type);
        fun close inst ({term, ...}: structure_term) t = Term.lambda (Term.map_types inst term) t;
        fun closures S found : candidate list =
          found |> map (fn (t, c, e, inst) =>
            {term = close inst S t, source = NONE, concept = SOME c, entry = e,
             from = K "", wrapped = NONE});
        (*the candidates on the structure written as w; S: w read alone*)
        fun over_parts form unprovided w S cands =
          let val (cands', parts) = close_over_parts thy S cands
          in resolve form unprovided parts (cands', w :: maps (fn f => f w) (the_list parts)) end;
        fun on_structure put by_type unprovided w S found =
          over_parts (recorded put by_type) unprovided w S
            (closures S found |> distinct (op aconv o apply2 #term));
        fun by_type unprovided =
          let val S = read_structure ctxt (map #typ (#binders at)) unknown r in
            (case fastype_of (#term S) of
              TVar _ =>
                let
                  fun whole T = typed_structure (Free ("structure_1__", T));
                  val owners = distinct (op =) (map (owner_of thy) (concepts_with_key thy key));
                  fun of_owner O =
                    let val s = whole (Logic.varifyT_global (#scheme (Concept_Type.the_info thy O)))
                    in closures s (entries_by_type ctxt key (#term s)) end;
                  val indexed = whole unknown;
                  val cands = maps of_owner owners @
                    closures indexed (indexed_on ctxt key (#term indexed));
                in
                  resolve (recorded I true) unprovided NONE
                    (distinct (op aconv o apply2 #term) cands, [r]) (fn () =>
                      let
                        val ctxt' = message_ctxt ();
                        val written = as_written_here r;
                        val reason =
                          (case Reading_Header.get ctxt of
                            SOME {concept, ...} =>
                              if provides ctxt concept key then
                                let val s = quote (Syntax.string_of_term ctxt' written) in
                                  SOME ("the type of " ^ s ^ " is not determined\nPlease annotate " ^
                                    s ^ " with its type")
                                end
                              else NONE
                          | NONE => NONE);
                      in cannot_resolve ctxt' ps key written
                        (the_default ("no concept provides " ^ quote (written_key thy key)) reason)
                      end)
                end
            | T =>
                (*a type known only in part, as "_ om": in messages as one not known (5.4, 12.2)*)
                on_structure I (exists_subtype is_TVar T) unprovided r S
                  (entries_by_type ctxt key (#term S)) (fn () =>
                    cannot_resolve (message_ctxt ()) ps key (as_written_here r)
                      (no_concept_provides ctxt key T (string_of_type ctxt {sorts = false} T)
                        (Syntax.string_of_term (message_ctxt ()) (as_written_here r)))))
          end;
        val same_sources =
          sources |> filter (fn {structure_term, ...} =>
            same_structure thy (r, written_structure structure_term));
        fun marks_on_r () =
          same_sources |> maps (fn {origin, structure_term, concepts} =>
            (case origin of
              Marked os => map (fn {meaning, pos, ...} => (meaning, pos)) os
            | Block =>
                map (fn c => (Const (c, dummyT) $ written_structure structure_term, Position.none)) concepts));
        fun of_sources () =
          let
            (*same_structure ignores major views. Abstract exactly the prefix that was
              written, not the source below it, or we would insert a view twice.*)
            val views = map dest_Const_name (#1 (Concept_Type.strip_major_views thy
              (Type.strip_constraints r)));
            fun written s =
              let val base = Concept_Type.below_major_views thy s in
                (*An ill-typed view in r is for ordinary inference to report.*)
                Concept_Type.apply_views thy views base handle Type.TYPE_MATCH => s
              end;
            fun abstract inst ({term, ...}: structure_term) =
              Term.lambda (written (Term.map_types inst term));
            (*On one major chain the same argument serves all the marks. Each
              candidate gets its own views, without changing source order (5.6).*)
            fun below ({structure_term = {term, ...}, ...}: source) =
              forall (fn {concepts, ...}: source =>
                is_some (Concept_Type.under_views_to thy (owner_of thy (hd concepts)) term))
                same_sources;
            val srcs =
              (case same_sources of
                _ :: _ :: _ =>
                  (case find_first below same_sources of
                    SOME {structure_term, ...} =>
                      map (fn {concepts, origin, ...} =>
                        {structure_term = structure_term, concepts = concepts, origin = origin}) same_sources
                  | NONE => same_sources)
              | _ => same_sources);
            val cands = source_candidates ctxt abstract srcs key
              |> earlier_sources thy same_sources;
            fun fallback () = by_type (marks_on_r ());
          in
            if read_by_type thy cands then fallback ()
            else
              let
                val S =
                  structure_in_candidates (#structure_term (nth srcs (the (#source (hd cands)))));
                val K = written (#term S);
                val w = if linked S then Type.constraint (fastype_of K) r else r;
              in
                over_parts (recorded I false) [] w {term = K, copies = #copies S} cands fallback
              end
          end;
      in
        (case (case strip_position r of h $ K => (strip_position h, K) | u => (u, u)) of
          (Const (c, _), K) =>
            if is_some (Concept_Type.get_info thy c) then
              let
                val S = read_structure ctxt (map #typ (#binders at)) unknown K;
                val K' = the_default (#term S) (Concept_Type.under_views_to thy (owner_of thy c) (#term S));
                fun put u = Const (c, fastype_of (#term S) --> HOLogic.boolT) $ u;
              in
                on_structure put false [] K S (structure_entries ctxt key [c] K') (fn () =>
                  cannot_resolve (message_ctxt ()) ps key (as_written_here r)
                    (quote (Long_Name.base_name c) ^ " does not provide " ^ quote (written_key thy key)))
              end
            else of_sources ()
        | _ => of_sources ())
      end

    (*a mark with its own arguments at the place, which asks the type of asked; its term asks it
      too*)
    and mark_node asked at t {kind, positions, head, args} =
      (case (inside, kind, args) of
        (NONE, Mark, [a]) => if Term.is_open a then a else t
      | (NONE, _, [u, a]) => head $ walk_at asked (comb_place at 2 1) u $ a
      | (SOME _, Annotation, [u, a]) =>
          let
            (*its scope is its term, so its structure is constrained here (used_constraint)*)
            val (c, K) = annotation_fact ctxt (named_bounds at) positions a;
            val a' = walk (comb_place at 2 2) a;
            val source =
              batch_source ctxt env next at (map #typ (#binders at)) c
                (#2 (the (concept_fact thy a'))) K NONE positions;
            val at_u = comb_place at 2 1;
            val env' =
              env |> map_marks (fn marks =>
                marks @
                 [{source = source, scope = SOME {root = #path at_u, depth = #depth at_u},
                   bracket = NONE, own = false, path = #path at}]);
            val u' = read_text ctxt env' inside reading asked at_u u;
            val a'' =
              (case used_constraint source of
                SOME T => constrain_structure thy T a'
              | NONE => a');
          in head $ u' $ a'' end
      | (SOME ins, _, _) =>
          nested_mark_error (message_ctxt ()) positions (named_bounds at t)
            (named_bounds at (List.last args)) ins
      | _ => raise TERM ("mark_node", [t]))

    (*asked: the type that the place asks (5.10)*)
    and walk_at asked at t =
      (case dest_mark ctxt t of
        SOME (m as {kind, args, ...}) =>
          let val (n, k) = (mark_arity kind, length args) in
            if k < n then plain asked at t
            else
              let
                val (own, extra) = chop n args;
                val node = Term.list_comb (#head m, own);
                val node' =
                  mark_node asked (funpow (k - n) fun_place at) node
                    {kind = kind, positions = #positions m, head = #head m, args = own};
              in Term.list_comb (node', map_index (fn (i, e) => walk (comb_place at k (n + i + 1)) e) extra) end
          end
      | NONE => plain asked at t)
    and plain asked at t =
      let
        fun walk_args at' m j args =
          map_index (fn (i, a) => walk (comb_place at' m (j + i)) a) args;
        (*the arguments of head, each at the type that the head's own type asks there (5.10)*)
        fun walk_asked at' m head args =
          map_index (fn (i, (a, asked')) => walk_at asked' (comb_place at' m (i + 1)) a)
            (args ~~ asked_types (Concept_View_Step.asked_type ctxt) asked head args);
        (*at a position that asks bool, through written types (5.10)*)
        val trigger_comb =
          (case dest_typed_trigger_comb t of
            NONE => NONE
          | SOME typed =>
              if asks_bool asked then SOME (true, typed)
              else Option.map (fn u => (false, (u, []))) (dest_trigger_comb t));
      in
        (case (trigger_comb, strip_comb t) of
          (SOME (at_bool, ((constraint, (key, body), args), spine)), _) =>
            let
              (*the written types from the outside in, each at the place of its application; the
                trigger's application inside them*)
              val (outside, at') =
                fold_map (fn (c, ops) => fn at_c =>
                  ((c, ops, at_c), comb_place at_c (length ops + 1) 1)) (rev spine) at;
              val m = length args + 1;
              (*the trigger: under its constraint, the first argument; else the head*)
              val trigger_at =
                if is_some constraint then comb_place at' m 1 else funpow (m - 1) fun_place at';
              (*the operands in writing order, then the head, as without written types*)
              val args' = walk_args at' m 2 args;
              val spine' =
                rev outside
                |> map (fn (c, ops, at_c) => (c, walk_args at_c (length ops + 1) 2 ops));
            in occurrence at' (payload_place trigger_at) at_bool constraint key body args' spine' end
        | (NONE, (u as Abs (x, T, b), args)) =>
            let
              val m = length args;
              (*the body of an abstraction not applied*)
              val asked_body = if null args then body_asks asked else asks_nothing;
              val b' = walk_at asked_body (body_place (funpow m fun_place at) u) b;
            in Term.list_comb (Abs (x, T, b'), walk_asked at m u args) end
        | (NONE, (head, args)) =>
            let val m = length args in
              (case (head, args, search) of
                (Const (\<^const_name>\<open>Ctr_Sugar.case_elem\<close>, _), pattern :: rest, Search _) =>
                  (*5.11 item 5: the pattern of a case clause*)
                  Term.list_comb (head,
                    read_text (Search_Pattern.put In_Case_Pattern ctxt) env inside reading
                      asks_nothing (comb_place at m 1) pattern :: walk_args at m 2 rest)
              | _ => Term.list_comb (head, walk_asked at m head args))
            end)
      end
    and walk at t = walk_at asks_nothing at t;
  in walk_at end;

(*Pass 1 of the ruling (5.4): the marks of the batch read in writing order, each structure term
  with the sources before it, one of the command's bracket with those of the bracket before it
  (5.5): the bracket; then the other marks, term by term, the function before the argument, a
  mark before its own term.  The bracket is read as if in every clause, once where the clauses
  cannot differ.  The scope of a mark is decided by its structure as read (marks plan 3.4).  The
  marks on one structure term that can govern one place share their inference parameters
  (share_parameters).
  The terms with the structures read, and env with the marks.*)
fun read_marks ctxt (reading as {next, table, ...}: reading) (env0: env)
    (its: (int * term) list) =
  let
    val thy = Proof_Context.theory_of ctxt;

    (*the marks, not those in their structure terms, in the order of the text; with the number of
      brackets around each*)
    fun collect nest at t acc =
      (case exact_mark ctxt t of
        SOME m =>
          let val acc' = (m, at, nest) :: acc in
            (case #args m of
              [u, _] => collect (if #kind m = Bracket then nest + 1 else nest) (comb_place at 2 1) u acc'
            | _ => acc')
          end
      | NONE =>
          (case dest_trigger t of
            SOME (_, body) =>
              (case form_of_body body of
                Explicit_Form r => collect nest (payload_place at) r acc
              | Implicit_Form => acc
              | Emptyset_Index => acc)
          | NONE =>
              (case t of
                u $ v => acc |> collect nest (fun_place at) u |> collect nest (arg_place at) v
              | Abs (_, _, b) => collect nest (body_place at t) b acc
              | _ => acc)));
    val nodes = rev (fold (fn (i, t) => collect 0 (term_place i t) t) its []);

    fun structure_arg ({args, ...}: mark_node) = List.last args;
    (*a mark of the kind at the place: whether it is own (batch_mark), as one of the bracket never
      is*)
    fun own kind (at: place) = kind <> Bracket andalso is_separate ctxt (hd (#path at));
    (*a structure mark: a whole term of the batch that is no statement of its own; in one that
      is, a mark at the top is written after a term of the text (4.3)*)
    fun whole ({kind, ...}: mark_node) (at: place) =
      kind = Mark andalso length (#path at) = 1 andalso not (own kind at);
    (*the place asks bool (5.10)*)
    fun place_asks_bool ({path = i :: steps, ...}: place) =
          asks_bool_at ctxt (the (AList.lookup (op =) its i)) steps
      | place_asks_bool _ = false;
    fun closed_bracket (m, _, _) = #kind m = Bracket andalso not (Term.is_open (structure_arg m));
    fun open_bracket (m, _, _) = #kind m = Bracket andalso Term.is_open (structure_arg m);

    (*the marks of the bracket on no variable of a clause as written, each by its first copy*)
    val closed_brackets =
      distinct (op = o apply2 #3) (sort (int_ord o apply2 #3) (filter closed_bracket nodes));

    (*those of them read once for the command, as the reading is the same in every clause: where
      nothing is to be read in the structure term, or no mark before it there is on a variable of a
      clause*)
    val once =
      closed_brackets |> filter (fn (m, _, nest) =>
        not (has_trigger (structure_arg m)) orelse
        forall (fn (_, _, j) => nest < j) (filter open_bracket nodes));

    (*the number of a mark in its bracket*)
    val bracket_numbers =
      nodes |> map_filter (fn (m, at, nest) => if #kind m = Bracket then SOME (#path at, nest) else NONE);
    fun bracket_number (at: place) = AList.lookup (op =) bracket_numbers (#path at);

    (*whether the mark of the kind at the place, with the scope, counts for what is read at the path
      (R3): it governs it; or it governs its whole clause, and the path is in a copy of a mark of
      the bracket, as the bracket stands in every clause (5.5)*)
    fun counts_at path kind (at: place) (scope: scope option) =
      governs (own kind at) (#path at) scope path orelse
      kind = Mark andalso (is_none scope orelse Option.map #root scope = #closure at) andalso
      exists (fn (m, at', _) =>
          #kind m = Bracket andalso is_prefix (op =) (#path (arg_place at')) path)
        nodes;

    (*the keys that no candidate reads in the structure terms of the marks read so far (R3)*)
    val pending = Unsynchronized.ref ([]: pending_key list);

    (*the marks in once, as read, by their numbers*)
    val read_brackets = Unsynchronized.ref ([]: (int * term) list);

    (*A mark read: the structure argument as read, and env with the mark.  R3: a key that no
      candidate reads in the structure term of a mark read before it, at a place that it counts for
      as read, which its concept provides; another copy of a mark of the bracket gives no such
      error that the first does not.  Copies that govern the whole command are one mark in env*)
    fun read_mark (m as {kind, positions, ...}: mark_node, at) env =
      let
        val number = bracket_number at;
        (*env with the marks that its structure term sees: of a bracket, those before it there (5.5)*)
        val seen =
          (case number of
            SOME n => map_marks (filter (fn {bracket = SOME i, ...} => i < n | _ => false)) env
          | NONE => env);
        val copy = is_some number andalso exists (fn {bracket, ...} => bracket = number) (#marks env);
        val a = structure_arg m;
        (*5.10: after e at a position that asks bool, with a trigger at its head through written
          types, no C K, the mark is C e, for the concept C that every candidate fitting those
          types and reading as a concept fact gives, known once e is read*)
        val proposition =
          kind = Mark andalso not (whole m at) andalso is_none (concept_fact thy a) andalso
          is_some (dest_typed_trigger_comb a) andalso place_asks_bool at;
        val written =
          if proposition then NONE
          else if kind = Bracket orelse whole m at then
            SOME (structure_concept ctxt (named_bounds at) positions a, without_type a)
          else if kind = Mark then SOME (marked_fact ctxt (named_bounds at) positions a)
          else SOME (annotation_fact ctxt (named_bounds at) positions a);
        val earlier = rev (! pending);
        val ins =
         {meaning =
            named_bounds at
              (as_written (case written of SOME (c, K) => Const (c, dummyT) $ K | NONE => a)),
          pos = (case positions of {pos, ...} :: _ => pos | [] => Position.none),
          pending = pending};
        val a' = read_text ctxt seen (SOME ins) reading asks_nothing (arg_place at) a;
        val (c, K) =
          (case (written, proposition_concepts ctxt (! table) a') of
            (SOME fact, _) => fact
          | (NONE, [C]) => (C, a)
          | (NONE, _) => marked_fact ctxt (named_bounds at) positions a);
        val K' =
          if proposition then a'
          else if kind = Bracket orelse whole m at then without_type a'
          else #2 (the (concept_fact thy a'));
        (*the type written around a bracket's or a whole mark's structure, taken off it (R6.1)*)
        val written_type =
          (case strip_position a' of
            Const ("_type_constraint_", Type ("fun", [W, _])) $ _ =>
              if kind = Bracket orelse whole m at then SOME W else NONE
          | _ => NONE);
        val (scope, K'', bound_types) = scope_of kind at K';
        val _ =
          (case
            find_first (fn {key, path, ...} =>
              not copy andalso counts_at path kind at scope andalso provides ctxt c key) earlier of
            SOME u => resolved_later_error (Placeholders.put (! table) ctxt) u (named_bounds at K)
          | NONE => ());
        (*brackets, annotations and marks whose scope a binder limits are never refused*)
        val _ =
          if kind = Mark andalso is_none scope then check_statement_mark ctxt positions K K' else ();
        val source = batch_source ctxt env next at bound_types c K'' K written_type positions;
        val a'' = if whole m at orelse proposition then Const (c, dummyT) $ a' else a';
        val _ =
          if exists (fn (_, at', _) => #path at' = #path at) once then
            Unsynchronized.change read_brackets (cons (the number, a''))
          else ();
      in
        (a'', env |> not (copy andalso is_none scope) ? map_marks (fn marks =>
          marks @
           [{source = source, scope = scope, bracket = number, own = own kind at, path = #path at}]))
      end;

    fun read_once (m, at) env =
      (case Option.mapPartial (AList.lookup (op =) (! read_brackets)) (bracket_number at) of
        SOME a' => (a', env)
      | NONE => read_mark (m, at) env);

    (*The bracket comes before the marks of terms that it is not around, those on the parameters
      of concept_instance.  Where it has a mark on a variable of a clause, it is around every term
      of the batch, and the walk reads it first*)
    val env1 =
      if exists open_bracket nodes then env0
      else fold (fn (m, at, _) => #2 o read_once (m, at)) closed_brackets env0;

    (*then one walk in the order of the text: the other marks, each before its own term*)
    fun mark walk at (m as {head, args, ...}: mark_node) env =
      let val (a', env') = read_once (m, at) env in
        (case args of
          [u, _] => walk (comb_place at 2 1) u env' |>> (fn u' => head $ u' $ a')
        | _ => (head $ a', env'))
      end;
    val (ts1, env2) =
      fold_map (fn (i, t) => walk_places ctxt mark (term_place i t) t) its env1
      |> share_parameters thy reading;

    (*what no mark read after it provides, and is no variable*)
    val _ =
      (case find_first #unread (rev (! pending)) of
        SOME {key, positions, ...} => no_candidate ctxt positions key
      | NONE => ());

    (*the inference parameters put on the marks*)
    val its' = map2 (fn (i, _) => pair i) its ts1 |> constrain_used ctxt (#marks env2);
  in (map #2 its', env2) end;

(*the sources of the marks of a reading that govern the whole statement*)
fun statement_sources (env: env) =
  map #source (filter (fn m => is_none (#scope m) andalso not (#own m)) (#marks env));

(*Level 3 of what is parsed so far, outside a check (2.4: the bare field names of record syntax):
  the command's brackets, then the marks of the statement parsed so far in writing order, each
  read by reading's pass over the marks with those before it, as a check reads them, in a context
  where they are no sources yet and nothing is reported.  A mark of the statement is rebuilt as it
  was written: a structure as a term of its own, the proposition after which a mark is written as
  the whole e of Trueprop e.  The brackets are read together, each mark of the statement alone; one
  whose reading fails is left out.  Each source has the position of its stored mark.*)
fun parsed_sources ctxt : source list =
  let
    val bracket = Proof_Context.bracket_of ctxt;
    val statement = #statement (Proof_Context.marks_of ctxt);
  in
    if null bracket andalso null statement then []
    else
      let
        val ctxt' =
          ctxt |> Statement_Sources.put (SOME (Read [])) |> Context_Position.set_visible false;
        fun statement_term ({term, pos, proposition, ...}: Proof_Context.mark) =
          let val mark = Proof_Context.structure_mark pos term
          in if proposition then Const (\<^const_name>\<open>Trueprop\<close>, dummyT) $ mark else mark end;
        val (groups, terms) =
          (if null bracket then [] else [(bracket, Proof_Context.bracket_term ctxt Term.dummy)]) @
            map (fn m => ([m], statement_term m)) statement
          |> split_list;
        val ts = terms |> prepare_parsed ctxt' |> expand_written ctxt';
        val reading = start_reading (next_index ts) (Placeholders.get ctxt');
        fun stored m ({source, scope, bracket, own, path}: batch_mark) : batch_mark =
          {source = stored_source m source, scope = scope, bracket = bracket, own = own, path = path};
        fun read (it, ms) env =
          the_default env (try (fn () =>
            let
              val env' = #2 (read_marks ctxt' reading env [it]);
              val (old, new) = chop (length (#marks env)) (#marks env');
            in map_marks (K (old @ map2 stored ms new)) env' end) ());
      in statement_sources (fold read (map_index I ts ~~ groups) (context_env ctxt')) end
  end;


(*t without the marks that govern a whole statement: each stands for its proposition*)
fun drop_marks ctxt t =
  (case exact_mark ctxt t of
    SOME {kind = Mark, args = [a], ...} => drop_marks ctxt a
  | _ =>
      (case t of
        u $ v => drop_marks ctxt u $ drop_marks ctxt v
      | Abs (x, T, b) => Abs (x, T, drop_marks ctxt b)
      | _ => t));


(* the classes of a header *)

(*The statement e that a parsed and closed proposition Trueprop e of a header is as a whole
  (CONCEPT_DESIGN_D_NOTATION.md 6 "整条"), as written: under no outer \<And> but one over a
  variable that occurs only as the one that a trigger carries (2.4), which becomes that free
  variable; without the constraints and the marks around it.  NONE where it is no whole
  statement*)
fun whole_statement ctxt t =
  let
    (*Bound i occurs other than as the variable that a trigger carries*)
    fun outside i (Const (c, _) $ Abs (_, _, body)) =
          not (c = trigger_head andalso is_some (carried_variable body)) andalso outside (i + 1) body
      | outside i (u $ v) = outside i u orelse outside i v
      | outside i (Abs (_, _, b)) = outside (i + 1) b
      | outside i (Bound j) = i = j
      | outside _ _ = false;
    (*a mark means its first argument, as at the exit of a check*)
    fun unmark e =
      (case exact_mark ctxt (unconstrained e) of
        SOME {args = a :: _, ...} => unmark a
      | _ => unconstrained e);
    fun whole u =
      (case unconstrained u of
        Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs (x, T, b) =>
          if outside 0 b then NONE else whole (Term.subst_bound (Free (x, T), b))
      | Const (\<^const_name>\<open>Trueprop\<close>, _) $ e => SOME (unmark e)
      | _ => NONE);
  in whole t end;

(*the concept fact C K that a whole statement of a header says, for its class: every
  abbreviation and composite name written in it expanded, as the check expands them, and every
  constraint stripped*)
fun header_fact ctxt e =
  let val abbreviated = can (Consts.the_abbreviation (Proof_Context.consts_of ctxt)) in
    concept_fact (Proof_Context.theory_of ctxt)
      (Type.strip_constraints (singleton (expand_abbreviations abbreviated ctxt) e))
  end;

(*The class of a proposition of the header of X (PLAN.md 4), by its whole statement e as
  written: a candidate of class 2, whose concept fact is on the structure under views of major
  parents; a candidate of class 4, whose concept fact is on another structure, with its concept
  fact C K: as written where e is written as one, else expanded (header_fact); a trigger at the
  head of e, through written types (5.10); neither*)
datatype header_class =
  Class2_Candidate |
  Class4_Candidate of term * (string * term) |
  Trigger_Head of term |
  Neither;

fun header_class ctxt X t =
  let val thy = Proof_Context.theory_of ctxt in
    (case whole_statement ctxt (singleton (expand_written ctxt) t) of
      NONE => Neither
    | SOME e =>
        (case header_fact ctxt e of
          SOME (fact as (_, K)) =>
            if same_structure thy (K, structure_of thy X) then Class2_Candidate
            else Class4_Candidate (e, the_default fact (concept_fact thy e))
        | NONE => if is_some (dest_typed_trigger_comb e) then Trigger_Head e else Neither))
  end;

(*Class 2 (6.3.2): a candidate checked alone, in a context without X's table, the views inserted
  by the check: the checked proposition and its parent edge, by the test of the declaration
  (Concept_Package.dest_edge)*)
fun class2_edge ctxt X t =
  let
    val thy = Proof_Context.theory_of ctxt;
    val checked = Syntax.check_prop ctxt t;
  in Option.map (pair checked) (Concept_Package.dest_edge thy (structure_of thy X) checked) end;

(*a proposition of the header of X of class 2: checked, with its parent edge*)
fun class2 ctxt X t =
  (case header_class ctxt X t of
    Class2_Candidate => class2_edge ctxt X t
  | _ => NONE);

(*t0 before the reading, t1 after it: an outermost \<And> whose variable occurred before the
  reading and does not after it is removed, Pure's test at the exit of the check (strip_term)
  applied before inference: a command that closed over the variable a trigger carries gets the
  proposition where the name was never free (2.4)*)
fun drop_vacated (Const ("_type_constraint_", _) $ t0) ((c as Const ("_type_constraint_", _)) $ t1) =
      c $ drop_vacated t0 t1
  | drop_vacated (Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs (_, _, b0))
        ((a as Const (\<^const_name>\<open>Pure.all\<close>, _)) $ Abs (x, T, b1)) =
      let val b1' = drop_vacated b0 b1 in
        if Term.is_dependent b0 andalso not (Term.is_dependent b1') then Term.incr_boundvars ~1 b1'
        else a $ Abs (x, T, b1')
      end
  | drop_vacated _ t1 = t1;


(* structures left unmarked: the judging function of 9.5 and its warning *)

(*An unmarked concept fact C K of a statement, for the occurrences in the implicit form that no
  structure reads as the statement stands and that read as K's where C K is marked (9.5): C; K as
  messages print it; C's type at K's type arguments as K alone reads, none where they are not
  determined; whether no binder of the statement binds a variable of K; for each field with such
  occurrences, its path and their keys, each once, in the order of read_marks (outer before
  inner, else left before right)*)
type unmarked_structure =
 {concept: string, structure_term: term, concept_type: typ option, premise: bool,
  keys: (string * string list) list};

(*What the warning quotes of an unmarked structure beside its entry (12.2), as written terms: its
  concept fact as written, its composite names expanded (7.3), and the fact's first position; C K
  as the trial readings write it in a subscript; each key with the first position of its first
  occurrence in the text that counts, in the order of the text*)
type unmarked_quotes =
 {fact: term, fact_pos: Position.T, subscript: term, keys: (string * Position.T) list};

(*the subterm of the batch ts at the path of a place; through a trigger payload, in the frame of
  the payload's body (only positions are read there)*)
fun term_at ts (i :: p) =
      fold (fn k => fn t =>
        (case (k, t) of
          (0, u $ _) => u
        | (_, _ $ v) => v
        | (_, Abs (_, _, b)) => b
        | _ => raise TERM ("term_at", [t]))) p (nth ts i)
  | term_at _ [] = raise TERM ("term_at", []);

(*f at the path p below the index of a term of the batch (term_place), followed in the frame of
  the place: a trigger's payload entered as read_marks enters it*)
fun map_at [] f t = f t
  | map_at (0 :: p) f (u $ v) = map_at p f u $ v
  | map_at (1 :: 0 :: p) f ((h as Const (c, _)) $ Abs (x, T, body)) =
      if c <> trigger_head then h $ Abs (x, T, map_at p f body)
      else
        (case form_of_body body of
          Explicit_Form r => h $ Abs (x, T, body_of_form T (Explicit_Form (map_at p f r)))
        | _ => raise TERM ("map_at", [body]))
  | map_at (_ :: p) f (u $ v) = u $ map_at p f v
  | map_at (_ :: p) f (Abs (x, T, b)) = Abs (x, T, map_at p f b)
  | map_at _ _ t = raise TERM ("map_at", [t]);

(*The occurrences in the implicit form, each with its key and place, and the concept facts, each
  with its concept, structure and place, of the term t number i of a batch, in the order of
  read_marks: the node, then the function, then the argument.  Nothing in the structure term of a
  mark; only occurrences in a written structure and in the structure term of a concept fact.*)
fun occurrences_and_facts ctxt i t =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun walk take_facts at t (acc as (occs, cfs)) =
      (case exact_mark ctxt t of
        SOME ({args = [u, _], ...}: mark_node) => walk take_facts (comb_place at 2 1) u acc
      | SOME _ => acc
      | NONE =>
          (case dest_trigger t of
            SOME (key, body) =>
              (case form_of_body body of
                Implicit_Form => ((key, at) :: occs, cfs)
              | Explicit_Form r => walk false (payload_place at) r acc
              | Emptyset_Index => acc)
          | NONE =>
              (case (if take_facts then concept_fact thy t else NONE) of
                (*the fact again, its facts off: K at its own place*)
                SOME (c, K) => walk false at t (occs, (c, K, at) :: cfs)
              | NONE =>
                  (case t of
                    u $ v =>
                      acc |> walk take_facts (fun_place at) u |> walk take_facts (arg_place at) v
                  | Abs (_, _, b) => walk take_facts (body_place at t) b acc
                  | _ => acc))));
    val (occs, cfs) = walk true (term_place i t) t ([], []);
  in (rev occs, rev cfs) end;

(*The type of the concept c at the type arguments of K, the structure of an unmarked c K, as K
  alone reads (5.5): the type that Concept_Package.dest_written reads back; none where the match
  fails or an argument is not determined*)
fun unmarked_concept_type ctxt c K bound_types =
  let
    val thy = Proof_Context.theory_of ctxt;
    val {term, ...}: structure_term = read_mark_structure ctxt bound_types c K NONE;
    val K' = the_default term (Concept_Type.under_views_to thy (owner_of thy c) term);
    val Ts = map #2 (Concept_Type.parameters_at thy c (fastype_of K'));
  in
    if exists (fn T => Term.exists_subtype is_TVar T orelse Concept_Type.has_dummy T) Ts then NONE
    else SOME (Type (c, Ts))
  end
  handle Type.TYPE_MATCH => NONE;

(*whether the judgment may find anything in the terms: a trigger, and a constant from which a
  concept fact can come after expand_written: a concept, an instance or a view (5.10), a
  composite name*)
fun worth_judging thy ts =
  let
    val mentions_concept =
      Term.exists_Const (fn (c, _) =>
        is_some (Concept_Type.get_info thy c) orelse
        is_some (Concept_Instance.concept_of_constant thy c) orelse
        Concept_Type.is_composite_name thy c);
  in exists has_trigger ts andalso exists mentions_concept ts end;

(*What the judgment of unmarked_structures' builds on the fields of one statement, handed to
  answer: the unmarked concept facts with their occurrences; as_K, an occurrence written with the
  structure of a fact; reads, a trial reading; entry, the judgment of a fact, with the paths of the
  fact and of the occurrences that it reports.  none where there is nothing to judge or the
  statement cannot be judged*)
fun judging ctxt (fields: (string * term list) list) none answer =
  let
    val thy = Proof_Context.theory_of ctxt;
    val ts0 = maps #2 fields;
  in
    if not (worth_judging thy ts0) then none
    else
      the_default none (try (fn () =>
        let
          val ctxt' = type_fit_reading ctxt;
          val field_of = flat (map_index (fn (f, (_, ts)) => map (K f) ts) fields);
          (*the batch as written, its composite names expanded (7.3), from which a concept fact
            is quoted: the rest of expand_written leaves a concept fact found where it is, as
            what it expands is in a written structure, or an e at a position that asks bool,
            which becomes C e in place*)
          val written = prepare_parsed ctxt' ts0 |> expand_composite_names ctxt';
          val ts = written |> expand_written ctxt' |> Concept_View_Step.copy_written_types ctxt';
          val found = map_index (uncurry (occurrences_and_facts ctxt')) ts;
          val occs = map_index I (maps #1 found);
          fun own (at: place) = is_separate ctxt' (hd (#path at));
          (*the first position of the occurrence at the place: of the constraint around its
            trigger*)
          fun occurrence_pos ({path, ...}: place) =
            (case split_last path of
              (p as _ :: _, _) =>
                (case term_at ts p of
                  t as c $ _ => if is_position c then first_pos ctxt' t else Position.none
                | _ => Position.none)
            | _ => Position.none);

          (*one concept, structure and scope, and one term where it governs only its own: one
            concept fact, the first*)
          val facts =
            maps #2 found |> distinct (fn ((c1, K1, at1), (c2, K2, at2)) =>
              let val ((s1, L1, _), (s2, L2, _)) = (scope_of Mark at1 K1, scope_of Mark at2 K2) in
                c1 = c2 andalso s1 = s2 andalso same_structure thy (L1, L2) andalso
                (not (own at1 orelse own at2) orelse hd (#path at1) = hd (#path at2))
              end);
          (*K at the depth of the place*)
          fun shifted (_, K, at0: place) (at: place) =
            Term.incr_boundvars (#depth at - #depth at0) K;
          (*the occurrences that the mark of the concept fact would govern, outside it, whose keys
            its concept provides*)
          fun governed (fact as (c, K, at0)) =
            let val (scope, _, _) = scope_of Mark at0 K in
              (fact, occs |> filter (fn (_, (key, at)) =>
                governs (own at0) (#path at0) scope (#path at) andalso
                not (is_prefix (op =) (#path at0) (#path at)) andalso provides ctxt' c key))
            end;
          val facts1 = map governed facts |> filter_out (null o #2);
        in
          if null facts1 then none
          else
            let
              (*the sources as the statement stands*)
              val env =
                if not (exists has_mark ts) then context_env ctxt'
                else
                  let val ctxt'' = Statement_Sources.put (SOME (Read [])) ctxt' in
                    #2 (read_marks ctxt''
                      (start_reading (next_index ts) (Placeholders.get ctxt''))
                      (context_env ctxt'') (reading_order ctxt' ts))
                  end;
              val sources =
                map (fn (_, (_, at)) => Lazy.lazy (fn () => sources_at thy env at)) occs;
              fun sources_of i = Lazy.force (nth sources i);

              (*the mark of the concept fact would merge into a source at the occurrence and give
                its key nothing new there (merge_sources)*)
              fun merged_alike (fact as (c, _, _)) (i, (key, at)) =
                let
                  val owner = owner_of thy c;
                  fun merges ({structure_term, concepts, ...}: source) =
                    owner_of thy (hd concepts) = owner andalso
                    same_structure thy (written_structure structure_term, shifted fact at);
                in
                  (case find_first merges (sources_of i) of
                    SOME {structure_term = {term, ...}, concepts, ...} =>
                      member (op =) concepts c orelse
                        let
                          val K = the_default term (Concept_Type.under_views_to thy owner term);
                          fun entries cs = map #1 (concept_entries ctxt' key cs K);
                        in eq_set (op aconv) (entries concepts, entries (concepts @ [c])) end
                  | NONE => false)
                end;
              val unmarked =
                map (fn (fact, cands) => (fact, filter_out (merged_alike fact) cands)) facts1
                |> filter_out (null o #2);
            in
              if null unmarked then none
              else
                let
                  (*the statement with its unmarked concept facts marked, each occurrence at a place
                    of W written with the structure given there*)
                  fun trial W =
                    let
                      fun subscript r (h $ Abs (x, T, _)) =
                            h $ Abs (x, T, body_of_form T (Explicit_Form r))
                        | subscript _ t = raise TERM ("subscript", [t]);
                      val mark = Proof_Context.structure_mark Position.none;
                      fun edit i =
                        fold (fn (at: place, r) =>
                          hd (#path at) = i ? map_at (tl (#path at)) (subscript r)) W #>
                        fold (fn ((_, _, at: place), _) =>
                          hd (#path at) = i ? map_at (tl (#path at)) mark) unmarked;
                    in map_index (uncurry edit) ts end;
                  fun reads W = can (Syntax.check_terms ctxt') (trial W);
                  (*whether a single reading can count an occurrence: the statement with its
                    unmarked concept facts marked reads, and an occurrence stays undecided in it,
                    or the statement does not read the same without the marks*)
                  val single_readings = Lazy.lazy (fn () =>
                    (case try (Syntax.check_terms ctxt') (trial []) of
                      NONE => false
                    | SOME rs =>
                        exists (Term.exists_subterm Term.is_dummy_pattern) rs orelse
                        (case try (Syntax.check_terms ctxt') ts of
                          NONE => true
                        | SOME ws => not (eq_list (op aconv) (rs, ws)))));

                  (*the structures that may read an occurrence as the statement stands: each source
                    at it that gives its key a candidate, and Isabelle's default structure where it
                    gives the key one; as written*)
                  fun alternatives_of i key =
                    (sources_of i
                      |> filter (fn S => not (null (source_candidates ctxt' close_over [S] key)))
                      |> map (as_written o written_structure o #structure_term)) @
                    (case Syntax_Trans.default_struct ctxt' of
                      SOME x =>
                        if null (default_candidates ctxt' key 0) then [] else [Free (x, dummyT)]
                    | NONE => []);
                  val alternatives =
                    map (fn (i, (key, _)) => Lazy.lazy (fn () => alternatives_of i key)) occs;
                  fun alternatives_at i = Lazy.force (nth alternatives i);

                  (*all the occurrences of the concept facts with the alternative r, read with it
                    at once*)
                  val judged = distinct (op = o apply2 #1) (maps #2 unmarked);
                  val groups = Unsynchronized.ref ([]: (term * (int list * bool)) list);
                  fun group r =
                    (case AList.lookup (op aconv) (! groups) r of
                      SOME g => g
                    | NONE =>
                        let
                          val members =
                            filter (fn (j, _) => member (op aconv) (alternatives_at j) r) judged;
                          val g =
                            (map #1 members, reads (map (fn (_, (_, at)) => (at, r)) members));
                        in groups := (r, g) :: ! groups; g end);
                  (*no structure reads the occurrence as the statement stands*)
                  val unread =
                    occs |> map (fn (i, (_, at)) => Lazy.lazy (fn () =>
                      not (exists (fn r =>
                          (case group r of
                            (_, true) => true
                          | ([_], false) => false
                          | (_, false) => reads [(at, r)]))
                        (alternatives_at i))));

                  (*the occurrence written with the structure of the concept fact*)
                  fun as_K (fact as (c, _, _)) (_, (_, at)) =
                    (at, Const (c, dummyT) $ as_written (shifted fact at));

                  fun entry (fact as (c, K, at0), cands) =
                    let
                      val all_fit = Lazy.lazy (fn () => reads (map (as_K fact) cands));
                      (*with one candidate, its single reading is that of all_fit*)
                      val several = length cands > 1;
                      fun counts (occ as (i, _)) =
                        (Lazy.force all_fit orelse
                          (several andalso Lazy.force single_readings andalso
                            reads [as_K fact occ])) andalso
                        Lazy.force (nth unread i);
                      (*each key with the position of its first occurrence in the text that
                        counts, and the path of that occurrence*)
                      fun field_keys (f, (path, _)) =
                        let
                          val in_field =
                            filter (fn (_, (_, at)) => nth field_of (hd (#path at)) = f) cands;
                          val in_text =
                            map (fn (occ as (_, (_, at))) => (occurrence_pos at, occ)) in_field
                            |> sort (Position.ord o apply2 #1);
                          fun counting key =
                            find_first (fn (_, occ as (_, (k, _))) => k = key andalso counts occ)
                              in_text
                            |> Option.map (fn (pos, (_, (_, at))) => ((key, pos), #path at));
                          val ks = distinct (op =) (map (#1 o #2) in_field);
                        in (path, map_filter counting ks) end;
                      val keys = filter_out (null o #2) (map_index field_keys fields);
                      val (scope, K', bound_types) = scope_of Mark at0 K;
                    in
                      if null keys then NONE
                      else
                        let val written_fact = term_at written (#path at0) in
                          SOME
                           (({concept = c,
                              structure_term = written_term (named_bounds at0 (without_type K)),
                              concept_type = unmarked_concept_type ctxt' c K' bound_types,
                              premise = is_none scope, keys = map (apsnd (map (#1 o #1))) keys},
                             {fact = written_term (named_bounds at0 written_fact),
                              fact_pos = first_pos ctxt' written_fact,
                              subscript = written_term (named_bounds at0 (Const (c, dummyT) $ K)),
                              keys = sort (Position.ord o apply2 #2) (maps (map #1 o #2) keys)}),
                            (#path at0, maps (map #2 o #2) keys))
                        end
                    end;
                in answer {unmarked = unmarked, as_K = as_K, reads = reads, entry = entry} end
            end
        end) ())
  end;

(*the entries of the fields of one statement, each with the paths of its fact and of the
  occurrences that it reports*)
fun judge_statement ctxt fields =
  judging ctxt fields [] (fn {unmarked, entry, ...} => map_filter entry unmarked);

(*whether the fields read with their unmarked concept facts marked and the occurrences at the
  places written with the structures of their facts (9.5); false where a place is not found*)
fun read_together ctxt fields places =
  judging ctxt fields false (fn {unmarked, as_K, reads, ...} =>
    reads (places |> maps (fn (fact_path, occurrence_paths) =>
      let
        val (fact, cands) =
          the (find_first (fn ((_, _, at0: place), _) => #path at0 = fact_path) unmarked);
        fun occurrence p = the (find_first (fn (_, (_, at: place)) => #path at = p) cands);
      in map (as_K fact o occurrence) occurrence_paths end)));

(*9.5, from the parses: the unmarked concept facts of one statement that it would need marked, in
  the order of the batch, each term in the order of read_marks.  fields: each its path and its
  parses, the premises first; ctxt: the context they were parsed in.  An occurrence counts for C K
  where C provides its key, the mark of C K would govern it, no structure reads it as the
  statement stands, and it reads as K's: by trial readings (5.9) of the statement with its
  unmarked concept facts marked, of the occurrences of C K all at once, and of each alone only
  where the marks leave an occurrence undecided or the statement does not read the same without
  them.  Where each term is a statement of its own (Proof_Context.statements_separate), each is
  judged alone first, by trial readings of that term only; where that gives entries and the batch
  has several statements, the batch is read with the occurrences that they report written with
  their structures, and they stand where it reads (14 item 113).  Empty where nothing counts or
  the statement cannot be judged; nothing reported, never an error.  Each with what its warning
  quotes.*)
fun unmarked_structures' ctxt fields =
  if not (worth_judging (Proof_Context.theory_of ctxt) (maps #2 fields)) then []
  else if Proof_Context.statements_separate ctxt then
    (*the sorts written anywhere in the batch first, as its check prepares them*)
    (case try (burrow (#2 o Proof_Context.prepare_sorts ctxt)) (map #2 fields) of
      SOME tss =>
        let
          val fields' = map #1 fields ~~ tss;
          (*each term alone; the places that its entries report, as places of the batch
            (term_place)*)
          val alone =
            maps (fn (path, ts) => map (pair path) ts) fields'
            |> map_index (fn (i, (path, t)) =>
              judge_statement ctxt [(path, [t])]
              |> map (apsnd (fn (fact, occurrences) =>
                (i :: tl fact, map (fn p => i :: tl p) occurrences))));
          (*the position types that a check appends are no statements*)
          val several = length (filter_out (can Logic.dest_type) (flat tss)) > 1;
          (*the batch read for the first entry of every term, then for the second, ...: each
            reading decides for the entries whose places it writes; two facts of one type report
            the same occurrence (14 item 108)*)
          fun stands j =
            not several orelse
              read_together ctxt fields'
                (map_filter (try (fn entries => #2 (nth entries j))) alone);
          val standing = map stands (0 upto fold (Integer.max o length) alone 0 - 1);
        in
          alone |> maps (map_index I #> map_filter (fn (j, (entry, _)) =>
            if nth standing j then SOME entry else NONE))
        end
    | NONE => [])
  else map #1 (judge_statement ctxt fields);

fun unmarked_structures ctxt fields = map #1 (unmarked_structures' ctxt fields);

(*whether a check says what the judgment finds (9.5, 12.2).  At a statement that reads, as a
  warning: by default in interactive mode, as Pure's show_markup*)
val unmarked_structure_warning =
  Attrib.setup_config_bool \<^binding>\<open>concept_unmarked_structure_warning\<close>
    (fn _ => Interactive.enabled ());

(*at a statement that the check refuses, on its error*)
val unmarked_structure_hint =
  Attrib.setup_config_bool \<^binding>\<open>concept_unmarked_structure_hint\<close> (K true);

(*the warning of an unmarked structure (12.2)*)
fun unmarked_warning_text ctxt
    (({structure_term, ...}, {fact, fact_pos, subscript, keys}):
      unmarked_structure * unmarked_quotes) =
  let
    val s = quote (Syntax.string_of_term ctxt structure_term);
    val fact_text = Syntax.string_of_term ctxt fact;
    val provided =
      map (fn (key, pos) => quote (quoted ctxt key Implicit_Form) ^ Position.here pos) keys;
    val subscripted = map (fn (key, _) => quote (quoted ctxt key (Explicit_Form subscript))) keys;
  in
    "The structure " ^ s ^ " does not provide " ^ Concept_Type.commas_and provided ^
      " here, as " ^ quote fact_text ^ Position.here fact_pos ^
      " is not marked as an implicit structure\nIf " ^ s ^ " is meant, please write " ^
      quote (fact_text ^ " \<lbrakk>structure\<rbrakk>") ^
      (case keys of [_] => " or " | _ => ", or ") ^ Concept_Type.commas_and subscripted
  end;

(*what the judgment finds on a batch (9.5): for each structure the text of its warning, in the
  order of the text*)
fun unmarked_texts ctxt written =
  unmarked_structures' ctxt [("", written)]
  |> sort (Position.ord o apply2 (#fact_pos o #2))
  |> map (unmarked_warning_text ctxt);

(*Around the stages of a term check in a visible context (9.5).  At a statement that the stages
  refuse, the texts follow the message of the error; at one that reads, each is a warning.
  Each where its option is on; trial readings are not visible.  The batch is as the stages get
  it: prepared, the position types appended (Syntax_Phases.check_terms_marks); preparing it
  again, as the judgment does, changes nothing.*)
fun say_unmarked_structures (ctxt, written) run () =
  if not (Context_Position.is_visible ctxt) then run ()
  else
    let
      val result =
        run () handle exn as ERROR msg =>
          (case
            if Config.get ctxt unmarked_structure_hint then unmarked_texts ctxt written else []
           of
            [] => Exn.reraise exn
          | lines => error (cat_lines (msg :: lines)));
      val _ =
        if Config.get ctxt unmarked_structure_warning
        then List.app warning (unmarked_texts ctxt written) else ();
    in result end;

(*at the package's refusal of a clause that its check has read: the texts follow its message, as
  at a refusal of the check.  The propositions are as given to the check, constrained to prop as
  Syntax.check_props does; judged outside the check, so without positions and in the order of
  the judgment*)
fun clause_refused (ctxt, props) msg =
  if Context_Position.is_visible ctxt andalso Config.get ctxt unmarked_structure_hint
  then cat_lines (msg :: unmarked_texts ctxt (map (Type.constraint propT) props)) else msg;


(* the term check *)

(*The parts of the written structures, each written into its slot as it stands in the structure
  (5.7); the occurrences inside first.  A slot left open would be read as a "_".  The slots of a
  placeholder that an earlier check has left (5.11) are filled already.*)
fun write_parts table =
  let
    fun parts_at (Var (xi, _)) =
          (case Vartab.lookup table xi of
            SOME ({parts = SOME parts, copies, ...}: placeholder) => SOME (parts, copies - 1)
          | _ => NONE)
      | parts_at _ = NONE;
    fun write t =
      (case strip_comb t of
        (Abs (x, T, b), args) => Term.list_comb (Abs (x, T, write b), map write args)
      | (h, args) =>
          (case (parts_at h, map write args) of
            (SOME (parts, n), w :: args') =>
              let
                val (slots, operands) = chop n args';
                val slots' = if exists Term.is_dummy_pattern slots then parts w else slots;
              in Term.list_comb (h, w :: slots' @ operands) end
          | (_, args') => Term.list_comb (h, args')));
    fun has_parts (_, {parts, ...}: placeholder) = is_some parts;
  in if Vartab.exists has_parts table then map write else I end;

(*Zone D's term check at stage ~200, with the step that inserts the views of major parents
  around it (SPEC_v4 3.4): composite names and propositions expanded; A0, the types written on
  binders copied; zone D's reading, the marks first; A4, the views inserted, by the concepts of
  the variables in the batch as zone D left it; then the parts of the written structures, which
  A4 so sees once (write_parts).
  It is registered through Syntax_Phases.marks_term_check, which runs it once per check.  Level 3
  holds for the rest of the check (Statement_Sources).*)
fun check written ctxt =
  let
    (*a check of a search pattern goes on from the index and the placeholders of its read (5.11)*)
    val search_var = (case Search_Pattern.get ctxt of Search var => SOME var | _ => NONE);
    val (first, start) =
      (case search_var of
        SOME var => Synchronized.value var
      | NONE => (0, Placeholders.get ctxt));
    val ctxt1 =
      (if is_some (Statement_Sources.get ctxt) then ctxt
       else Statement_Sources.put (SOME (Parsed (Lazy.lazy (fn () => parsed_sources ctxt)))) ctxt)
      |> is_some search_var ? Placeholders.put start;
  in
    written
    |> expand_written ctxt
    |> Concept_View_Step.around ctxt1 (fn ts0 =>
        if exists (fn t => has_trigger t orelse has_mark t) ts0 then
          let
            val reading as {next, table, position_types, reports} =
              start_reading (Int.max (next_index ts0, first)) start;
            val separate = is_separate ctxt;
            val its = reading_order ctxt ts0;
            val (ts, env) = read_marks ctxt reading (context_env ctxt) its;
            fun read (i, _) t =
              (i, read_text ctxt env NONE reading asks_nothing (term_place i t) t
                |> separate i ? drop_marks ctxt);
            val read_its = sort (int_ord o apply2 #1) (map2 read its ts);
            (*level 3, for the messages of this check (P1.7): the marks that govern every term,
              those of the bracket read first*)
            val statement = statement_sources env;
            (*the TYPE term that the check appends for a position (Syntax_Phases.check_terms_marks),
              by which it reports the type there: of an occurrence that became a placeholder*)
            fun position_term t =
              (case try Logic.dest_type t of
                SOME (TVar (xi, _)) =>
                  (case Vartab.lookup (! position_types) xi of
                    SOME T => Logic.mk_type T
                  | NONE => t)
              | _ => t);
            val ts1 = map2 drop_vacated ts0 (map #2 read_its)
              |> not (Vartab.is_empty (! position_types)) ? map position_term;
            val ctxt' = ctxt
              |> Placeholders.put (! table)
              |> Statement_Sources.put (SOME (Read statement))
              |> Syntax_Phases.add_term_check_reports
                (fn () => maps (fn f => f ()) (rev (! reports)));
            (*and hands both on*)
            val _ = Option.app (fn var => Synchronized.change var (K (! next, ! table))) search_var;
          in SOME (ts1, ctxt') end
        else NONE)
    |> (fn (ts, ctxt') => (write_parts (Placeholders.get ctxt') ts, ctxt'))
  end;



(** the temporary placeholder check, at stage ~1 (E1 (a)) **)

(*the error of paragraphs on placeholders, each with the positions of its occurrence, in the
  order of the text (5.8)*)
fun placeholder_error (paragraphs: (Term_Position.T list * string) list) =
  paragraphs
  |> map (fn (ps, s) =>
    (the_default ~1 (Option.mapPartial (Position.offset_of o #pos) (try hd ps)), s))
  |> sort (int_ord o apply2 #1)
  |> map #2 |> space_implode "\n\n" |> error;

(*rounds of type inference on the batch, each placeholder typed by what is known of it; then
  each placeholder is replaced by its choice, or the undecided ones are reported.  In a search
  pattern none is decided (5.11 item 6)*)
fun placeholder_check ts ctxt =
  let val table = Placeholders.get ctxt in
    if Vartab.is_empty table orelse searching ctxt then NONE
    else
      let
        val thy = Proof_Context.theory_of ctxt;
        val phs = Vartab.dest table;
        (*above the candidates' own parameters too, which stay (parameters) and need not occur in
          ts*)
        val base =
          next_index
            (ts @ maps (fn (_, {candidates, ...}: placeholder) => map #term candidates) phs);
        (*each placeholder's emission takes the indices that its candidates' types take*)
        val offsets =
          #1 (fold (fn (xi, {candidates, ...}: placeholder) => fn (tab, i) =>
              (Vartab.update (xi, i) tab, i + fold (Integer.max o span o #term) candidates 1))
            phs (Vartab.empty, base));
        fun offset xi = the (Vartab.lookup offsets xi);

        (*state: the type written for each placeholder, and its choice once decided*)
        val init =
          Vartab.make (phs |> map (fn (xi, {candidates, ...}) =>
            (xi, case candidates of
              [g] => (pattern_of g, SOME 0)
            | _ => (anti_unify thy [] schematic_fresh (map pattern_of candidates), NONE))));

        (*the type of stage ~200 stays on the placeholder: the types reported at positions
          (position_types) have its parameters*)
        fun write state =
          Term.map_aterms (fn v as Var (xi, _) =>
              (case Vartab.lookup state xi of
                SOME (U, _) => Type.constraint (parameters (offset xi) U) v
              | NONE => v)
            | t => t);

        fun types_of ts' =
          fold (Term.fold_aterms (fn Var (xi, T) => Vartab.defined table xi ? Vartab.update (xi, T)
            | _ => I)) ts' Vartab.empty;

        fun round state =
          let
            val inferred = Type_Infer_Context.infer_types ctxt (map (write state) ts);
            val taus = types_of inferred;
            val (changed, state') =
              Vartab.fold (fn (xi, (U, choice)) => fn (changed, st) =>
                (case choice of
                  SOME _ => (changed, st)
                | NONE =>
                    let val {key, candidates, ...} = the (Vartab.lookup table xi) in
                      (case examine thy key candidates (the (Vartab.lookup taus xi)) of
                        Decided k =>
                          (true, Vartab.update (xi, (pattern_of (nth candidates k), SOME k)) st)
                      | Refined V =>
                          if V = U then (changed, st) else (true, Vartab.update (xi, (V, NONE)) st)
                      | Waiting => (changed, st))
                    end)) state (false, state);
          in
            if changed andalso Vartab.exists (fn (_, (_, choice)) => is_none choice) state'
            then round state'
            else (state', taus, inferred)
          end;

        (*the rounds, then examining together where some are stuck (E2); fits: some combination of
          candidates fits*)
        fun rounds state =
          let
            val (state', taus, inferred) = round state;
            val stuck = Vartab.fold (fn (xi, (_, NONE)) => cons xi | _ => I) state' [];
            fun candidates_of xi = #candidates (the (Vartab.lookup table xi));
          in
            if null stuck then (state', taus, inferred, true)
            else
              (case examine_together thy
                  (map (fn xi => (#key (the (Vartab.lookup table xi)), candidates_of xi, the (Vartab.lookup taus xi))) stuck) of
                NONE => (state', taus, inferred, false)
              | SOME choices =>
                  (case map_filter (fn (xi, SOME k) => SOME (xi, k) | _ => NONE) (stuck ~~ choices) of
                    [] => (state', taus, inferred, true)
                  | decided =>
                      rounds (fold (fn (xi, k) =>
                        Vartab.update (xi, (pattern_of (nth (candidates_of xi) k), SOME k))) decided state')))
          end;

        val (state, taus, inferred, fits) = rounds init;

        (*the placeholder xi in the inferred terms: the binders above it, outermost first, and its
          first n arguments*)
        fun occurrence xi n =
          let
            fun find bs t =
              (case strip_comb t of
                (Var (xi', _), args) =>
                  if xi' = xi andalso length args >= n then SOME (rev bs, take n args)
                  else get_first (find bs) args
              | (Abs (x, T, b), args) =>
                  (case find ((x, T) :: bs) b of NONE => get_first (find bs) args | found => found)
              | (_, args) => get_first (find bs) args);
          in get_first (find []) inferred end;

        val undecided = Vartab.fold (fn (xi, (_, NONE)) => cons xi | _ => I) state [];
        val type_fit = Type_Fit.get ctxt;
        val errors =
          undecided |> map_filter (fn xi =>
            let
              val ph as {candidates, positions, copies, ...} = the (Vartab.lookup table xi);
              val tau = the (Vartab.lookup taus xi);
            in
              if type_fit andalso fits andalso not (null (remaining thy candidates tau)) then NONE
              else SOME (positions, final_message ctxt ph tau (occurrence xi copies))
            end);
        val _ = if null errors then () else placeholder_error errors;

        (*Keep the inferred batch: even a discarded argument may type another occurrence.
          A choice in the last round may still have to constrain the batch.*)
        fun stronger (xi, (U, SOME _)) = not (instance thy (the (Vartab.lookup taus xi), U))
          | stronger _ = false;
        val typed =
          if Vartab.exists stronger state then Type_Infer_Context.infer_types ctxt (map (write state) ts)
          else inferred;

        (*Replace a decided head at its inferred type, before reducing its application.
          In a trial reading an undecided head is a dummy.*)
        fun replace t =
          (case strip_comb t of
            (v as Var (xi, T), args) =>
              (case Vartab.lookup state xi of
                SOME (_, SOME k) =>
                  let
                    val {candidates, copies, ...} = the (Vartab.lookup table xi);
                    val g = nth candidates k;
                    val fresh = parameters (offset xi);
                    val u = Envir.expand_atom T (fresh (pattern_of g), Term.map_types fresh (original g));
                    val (cps, rest) = chop copies (map replace args);
                  in in_concept g (place I u cps rest) end
              | SOME (_, NONE) => Term.list_comb (Term.dummy_pattern T, map replace args)
              | NONE => Term.list_comb (v, map replace args))
          | (Abs (x, T, b), args) => Term.list_comb (Abs (x, T, replace b), map replace args)
          | (head, args) => Term.list_comb (head, map replace args));

        (*once for each placeholder, which may stand at several places (the parts of a written
          structure)*)
        fun reports () =
          phs |> maps (fn (xi, {key, positions, candidates, ...}: placeholder) =>
            (case Vartab.lookup state xi of
              SOME (_, SOME k) => reports_of_reading ctxt positions key (nth candidates k)
            | _ => []));
      in
        SOME
          (map (fn t => drop_vacated t (replace t)) typed,
           ctxt |> Placeholders.put Vartab.empty |> Syntax_Phases.add_term_check_reports reports)
      end
  end;



(** reading a search pattern (5.11) **)

(*the checks of candidates by themselves in one read: by the types of the candidate and of the
  place, made canonical, and the numbers of copies and operands at the place*)
structure Alone_Checks = Table
(
  type key = (typ * typ) * (int * int);
  val ord = prod_ord (prod_ord Term_Ord.typ_ord Term_Ord.typ_ord) (prod_ord int_ord int_ord);
);

(*the check by itself (5.11 item 7) of type P at a place of type tau with k copies and n
  operands: the copies unified with P's first arguments, then ((h :: P) x1 ... :: R) checked; the
  function putting a candidate for h*)
fun check_alone ctxt ((P, tau), (k, n)) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val P' = apart tau P;
    val Ts = take (k + n) (binder_types tau);
  in
    copies_unifier thy (take k Ts) P' (Int.max (Term.maxidx_of_typ tau, Term.maxidx_of_typ P'))
    |> Option.mapPartial (fn (env, _) =>
      let
        val typ = parameters 0 o Envir.norm_type env;
        fun typed T x = Type.constraint (typ T) (Free (x, dummyT));
        val (names, ctxt') = Variable.variant_fixes (replicate (k + n) "x" @ ["h"]) ctxt;
        val (xs, h) = split_last names;
        val t =
          Type.constraint (typ (funpow (k + n) range_type tau))
            (Term.list_comb (typed P' h, map2 typed Ts xs));
      in
        try (Syntax.check_term ctxt') t |> Option.map (fn u =>
          let
            val frees = Term.add_frees u [];
            fun free x = Free (x, the (AList.lookup (op =) frees x));
            val H = free h;
          in
            fn g =>
              Term.subst_free [(H, at_type thy g (fastype_of H))] u
              |> fold_rev Term.lambda (map free xs)
              |> Envir.beta_norm
          end)
      end)
  end;

(*the placeholders in t, each where it first stands: its type, the binders above it, outermost
  first, and its arguments*)
fun placeholders_in t =
  let
    fun walk bs u =
      (case strip_comb u of
        (v as Var (xi, T), args) =>
          (is_placeholder v ? Vartab.default (xi, (T, rev bs, args))) #> fold (walk bs) args
      | (Abs (x, T, b), args) => walk ((x, T) :: bs) b #> fold (walk bs) args
      | (_, args) => fold (walk bs) args);
  in walk [] t Vartab.empty end;

(*5.11 item 7: each placeholder of the checked term t with the candidates it keeps, at the type
  unified with its own, or as checked by itself (alone)*)
fun search_places ctxt alone table t =
  let
    val thy = Proof_Context.theory_of ctxt;
    val coercions = Config.get ctxt Subtyping.coercion_enabled;
    fun kept (xi, (tau, binders, args)) =
      let
        val ph as {candidates, copies, ...}: placeholder =
          (case Vartab.lookup table xi of
            SOME ph => ph
          | NONE => raise TERM ("read_search_pattern", [t]));
        val place = canonical_tvars tau;
        val shape = (copies, length args - copies);
        (*by itself only with coercions or a concept's type after the copies*)
        fun keep g =
          (case unifier thy (tau, pattern_of g) of
            SOME (env, _) => SOME (at_type thy g (Envir.norm_type env tau))
          | NONE =>
              if coercions orelse
                Concept_View_Step.raw_mentions thy (funpow copies range_type (pattern_of g))
              then
                alone ((canonical_tvars (pattern_of g), place), shape)
                |> Option.map (fn put => put g)
              else NONE);
      in ((xi, ph, tau, binders, args), map_filter keep candidates) end;
  in map kept (Vartab.dest (placeholders_in t)) end;

(*the paragraph of 12.2 for each placeholder that keeps no candidate, of the implicit form its
  first line alone (5.11 item 7)*)
fun search_paragraphs ctxt table places =
  let val message_ctxt = Placeholders.put table ctxt in
    places |> map_filter
      (fn ((_, ph as {key, positions, form, copies, ...}: placeholder, tau, binders, args), []) =>
          SOME (positions,
            (case form of
              Implicit_Form => no_fit message_ctxt positions key Implicit_Form tau
            | _ => final_message message_ctxt ph tau (SOME (binders, take copies args))))
        | _ => NONE)
  end;

(*a placeholder in the result (5.11, the contract), with the candidates it keeps: their inference
  parameters schematic*)
fun search_result ((xi, {form, ...}: placeholder, _, _, _), cands) =
  let fun schematic c = Term.map_types (schematic_parameters (Term.maxidx_of_term c + 1)) c
  in (xi, {candidates = map schematic cands, emptyset_index = is_emptyset_index form}) end;

(*5.11: one result for each parse tree that reads, in pattern mode; where parsing raises ERROR,
  the trees noted in Pure's check, in syntax_term_ord (item 8); where none gives a result, the
  paragraphs of all, each once.  Every check of the read goes on from one index and one table
  (item 9)*)
fun read_search_pattern ctxt0 s =
  let
    val ctxt =
      ctxt0
      |> Proof_Context.set_mode Proof_Context.mode_pattern
      |> Context_Position.set_visible false;
    val alone = Alone_Checks.apply_unsynchronized_cache (check_alone ctxt);
    (*what the checks made while parsing leave: those that a parse translation makes of a part
      by itself, and Pure's of the parse trees*)
    val parsed = Synchronized.var "Concept_Notation.read_search_pattern" (0, Vartab.empty);
    (*a tree checked, going on from there*)
    fun checked t =
      let
        val var =
          Synchronized.var "Concept_Notation.read_search_pattern" (Synchronized.value parsed);
        val u = Syntax.check_term (Search_Pattern.put (Search var) ctxt) t;
      in (#2 (Synchronized.value var), u) end;
    (*the paragraphs of a checked tree, else its result*)
    fun read (table, u) =
      let
        val places = search_places ctxt alone table u;
        val paragraphs = search_paragraphs ctxt table places;
      in (paragraphs, if null paragraphs then SOME (u, map search_result places) else NONE) end;
    val trees = Synchronized.var "Concept_Notation.read_search_pattern" ([]: term list);
    val parse_ctxt =
      ctxt
      |> Search_Pattern.put (Search parsed)
      |> Syntax_Phases.set_disambiguation (fn t => (Synchronized.change trees (cons t); t));
  in
    (case Exn.result (Syntax.parse_term parse_ctxt) s of
      Exn.Res t =>
        (case read (checked t) of
          (_, SOME result) => [result]
        | (paragraphs, NONE) => placeholder_error (distinct (op =) paragraphs))
    | Exn.Exn (exn as ERROR _) =>
        (case sort Term_Ord.syntax_term_ord (Synchronized.value trees) of
          noted as _ :: _ :: _ =>
            (case map_filter (fn t => SOME (checked t) handle ERROR _ => NONE) noted of
              [] => Exn.reraise exn
            | ok =>
                let val outcomes = map read ok in
                  (case map_filter #2 outcomes of
                    [] => placeholder_error (distinct (op =) (maps #1 outcomes))
                  | results => results)
                end)
        | _ => Exn.reraise exn)
    | Exn.Exn exn => Exn.reraise exn)
  end;



(** printing: folding operations back into notation (6.4 "打印", 6.8) **)

(* the reading when the type is known (E2) *)

(*what the occurrence of type tau reads as among these candidates: the matching ones that no
  matching one comes before, if they agree; their typed term at tau.  Before a wrapped one, only
  one that reads where it does (covers, 5.10).  Only printing asks it: the type variables only the
  term has stay as they are; where the term holds the printed term's structure, they are its own.*)
fun reading_at thy key (cands: candidate list) tau =
  let
    val matching = filter (matches thy tau) cands;
    fun beaten (g: candidate) =
      let
        val covering =
          if is_none (#wrapped g) then K true
          else
            let val env = #1 (the (unifier thy (tau, pattern_of g)))
            in fn h => covers thy tau env h g end;
      in exists (fn h => precedes thy key h g andalso covering h) matching end;
    val winners = filter_out beaten matching;
  in
    (case map (fn g => Envir.expand_atom tau (pattern_of g, #term g)) winners of
      t :: ts =>
        if forall (fn u => u aconv t) ts then SOME (t, hd winners) else NONE
    | [] => NONE)
  end;


(* the printing table (P1.1, P1.2) *)

(*the place of an entry in its table, its index there, which is in the order of 6.8 P2
  (build_table); after every entry*)
val no_place = 1000000;

fun number_of_slots thy key =
  if is_symbol_key key then
    length (filter (fn Delimiter _ => false | _ => true) (the_key thy key))
  else 0;

(*the row of an entry: the entry on a new structure ?R applied to new arguments, beta-normal;
  none unless its head is a constant and it keeps every argument*)
fun row_of thy concept key term (opt_structure: term option) =
  let
    val n = number_of_slots thy key;
    (*the type frees, the structure's among them, become schematic above the entry's own*)
    val varify =
      Term_Subst.generalizeT (Names.build (Names.add_tfree_names term))
        (Term.maxidx_of_term term + 1);
    val t = Term.map_types varify term;
    (*an entry that does not mention \<S> has no structure (P4)*)
    val (R, t') =
      (case opt_structure of
        SOME S =>
          let val S' = Term.map_types varify S in
            if Term.exists_subterm (fn u => u aconv S') t then
              let val R = Var (("R", 0), varify (fastype_of S))
              in (SOME R, Term.subst_free [(S', R)] t) end
            else (NONE, t)
          end
      | NONE => (NONE, t));
    val slots = map_index (fn (i, T) => Var (("a", i + 1), T)) (take n (binder_types (fastype_of t')));
    val pattern = Envir.beta_norm (Term.list_comb (t', slots));
  in
    if length slots = n andalso is_Const (head_of pattern) andalso
      forall (fn a => Term.exists_subterm (fn u => u aconv a) pattern) slots
    then SOME {pattern = pattern, key = key, slots = slots, structure_var = R, concepts = the_list concept}
    else NONE
  end;

(*the rows by head constant: from the table of each of the concepts, as table_of gives it, and
  the originals of symbols*)
fun compute_printing_table (concepts, table_of: string -> entry list) thy =
  let
    val of_concepts =
      concepts |> maps (fn name =>
        table_of name |> map_index I |> map_filter (fn (i, {key, term, ...}) =>
          row_of thy (SOME (name, i)) key term (SOME (structure_of thy name))));
    val of_originals =
      Symtab.dest (registry thy) |> maps (fn (key, {originals, ...}) =>
        originals |> map_filter (fn c => row_of thy NONE key (Const (c, const_type thy c)) NONE));
    (*an entry of an instance: its structure is the instance term, over the same variables*)
    fun instance_row {key, instance_term, term} =
      row_of thy NONE key term NONE |> Option.map (fn {pattern, key, slots, concepts, ...} =>
        {pattern = pattern, key = key, slots = slots, structure_var = SOME instance_term,
         concepts = concepts});
    val of_instances =
      Symtab.fold (fn (_, tables) =>
          append (maps (map_filter instance_row o Superseding.counting o #2) tables))
        (Instance_Entries.get thy) [];
    fun head ({pattern, ...}: row) = #1 (dest_Const (head_of pattern));
    (*rows with the same key, pattern and structure, but for the names of variables, are one,
      with the concepts of each, the most general first (ancestors before descendants), then by
      full name*)
    fun canonical (r as {key, pattern, structure_var, ...}: row) =
      let
        val rename =
          Term_Subst.instantiate
            (canonical_renaming (rev (Term.add_tvars pattern [])) (Term.add_tfrees pattern []), Vars.empty);
      in ((key, rename pattern, Option.map rename structure_var), r) end;
    fun same (((k1: string, p1, s1), _), ((k2, p2, s2), _)) =
      k1 = k2 andalso p1 aconv p2 andalso eq_option (op aconv) (s1, s2);
    fun most_general_first [] = []
      | most_general_first cs =
          let val c = the (find_first (fn c => not (exists (member (op =) (ancestors thy c)) cs)) cs)
          in c :: most_general_first (remove (op =) c cs) end;
    fun merged (group: ((string * term * term option) * row) list) =
      let
        val {pattern, key, slots, structure_var, ...} = #2 (hd group);
        val places = maps (#concepts o #2) group;
      in
        {pattern = pattern, key = key, slots = slots, structure_var = structure_var,
         concepts =
          most_general_first (sort_distinct string_ord (map #1 places))
          |> map (fn c => (c, the (AList.lookup (op =) places c)))}
      end;
    (*the displaced indexed constants, on their structure (2.11)*)
    val of_indexed =
      Symtab.dest (registry thy) |> maps (fn (key, {indexed, ...}) =>
        indexed |> map_filter (fn c =>
          let
            val T = const_type thy c;
            val S = Free ("\<S>", domain_type T);
          in row_of thy NONE key (Const (c, T) $ S) (SOME S) end));
  in
    Symtab.make_list (map (fn r => (head r, canonical r))
      (of_concepts @ of_originals @ of_instances @ of_indexed))
    |> Symtab.map (K (map merged o partition_eq same))
  end;


structure Printing_Cache = Theory_Cache
(
  type dep = Own_Entries.T * Templates.T * Instance_Entries.T;
  fun eq_dep ((a1, b1, c1), (a2, b2, c2)) =
    pointer_eq (a1, a2) andalso pointer_eq (b1, b2) andalso pointer_eq (c1, c2);
);

val printing_tables =
  Printing_Cache.make whole_limit
    (fn thy => (Own_Entries.get thy, Templates.get thy, Instance_Entries.get thy))
    (fn _ => fn thy => fn _: string =>
      compute_printing_table (Symtab.keys (Own_Entries.get thy), table thy) thy);
fun printing_table thy = printing_tables thy "";

(*the only setter of the header record: the rows are derived from the table, so they cannot
  disagree with it.  The concept is among the concepts of the rows as it will be once declared*)
fun put_header concept statement tbl classes ctxt =
  let
    val thy = Proof_Context.theory_of ctxt;
    val concepts = Symtab.keys (Symtab.default (concept, []) (Own_Entries.get thy));
    val rows = Lazy.lazy (fn () => compute_printing_table (concepts, table_with thy (concept, tbl)) thy);
  in
    Reading_Header.put
      (SOME {concept = concept, table = tbl, rows = rows, statement = statement,
        classes = classes}) ctxt
  end;


(* deciding the written form of one operation *)

(*the bare form of a name is read as the name: a trigger, no bound variable of the printed term,
  no keyword*)
fun bare_name_possible ctxt bound_names key =
  bare_trigger ctxt key andalso not (member (op =) bound_names key) andalso
  not (Syntax.is_keyword (Proof_Context.syntax_of ctxt) key);

(*the trigger of key at type T with the body*)
fun typed_trigger key T body = Const (trigger_head, (T --> T) --> T) $ payload key T body;

(*the trigger of key at type T, in the given form*)
fun trigger_of key T (form: term form) = typed_trigger key T (body_of_form T form);

(*The constant h at type T where it is not to be written with a symbol; notation: as
  original_notation gives it.  Where its print AST translation would do that (original_ast_tr',
  printed_symbol): the trigger of the symbol whose body is concept_by_name applied to h, which
  prints h by its name, out of reach of its translations.  Else h itself, which prints by its name
  (original_tr') or by Isabelle.*)
fun by_name thy notation T h =
  (case printed_symbol thy notation T of
    SOME key => typed_trigger key T (Const (concept_by_name, T --> T) $ h)
  | NONE => h);

(*t with every original constant by its name that would be written with a symbol*)
fun originals_by_name ctxt =
  let
    val thy = Proof_Context.theory_of ctxt;
    val notation_of = original_notation ctxt;
    fun walk (Abs (x, T, b)) = Abs (x, T, walk b)
      | walk t =
          let
            val (h, args) = strip_comb t;
            val h' =
              (case h of
                Const (c, T) => by_name thy (notation_of c (length args)) T h
              | Abs _ => walk h
              | _ => h);
          in Term.list_comb (h', map walk args) end;
  in walk end;

(*Another library glues the first delimiter of the key (the name, for a name) to what an index
  starts with, as Jinja's \<sqsubseteq>\<^bsub>: printed, k\<^bsub>r\<^esub> or k\<^sub>\<emptyset> would be read by that delimiter.  Asked of
  the grammar in force, uncached, as notation and no_notation change it (6.4 "打印" step 3).*)
fun glued ctxt key suffixes =
  let
    val first =
      if is_symbol_key key then
        (case find_first is_delimiter (the_key (Proof_Context.theory_of ctxt) key) of
          SOME (Delimiter d) => d
        | _ => "")
      else key;
    val syn = Proof_Context.syntax_of ctxt;
  in first <> "" andalso exists (fn s => Syntax.is_keyword syn (first ^ s)) suffixes end;

(*k\<^sub>\<emptyset> can be written for the key here: a symbol that no library glues to its index*)
fun emptyset_writable ctxt key =
  is_symbol_key key andalso not (glued ctxt key ["\<^sub>", "\<^sub>\<emptyset>"]);

(*the production of a name with a structure is in the grammar in force: unbundle no
  concept_name_subscript_syntax takes it away (8.4 step 3).  The answer is kept for the last syntax
  asked: a syntax never changes, every change makes a new one (Syntax.eq_syntax)*)
val name_index_answer = Synchronized.var "Concept_Notation.name_index_answer"
  (NONE: (Syntax.syntax * bool) option);

fun name_index_in_grammar ctxt =
  let
    val syn = Proof_Context.syntax_of ctxt;
    fun through (Parser.Node ({const, ...}, ts)) = const = "_concept_name_index" orelse exists through ts
      | through (Parser.Markup (_, ts)) = exists through ts
      | through (Parser.Tip _) = false;
    fun ask () =
      let
        val toks = Syntax.tokenize syn {raw = false} (Symbol_Pos.explode0 "x\<^bsub>x\<^esub>");
        val b =
          exists through (Syntax.parse syn "logic" (filter Lexicon.is_proper toks))
            handle ERROR _ => false;
        val _ = Synchronized.change name_index_answer (K (SOME (syn, b)));
      in b end;
  in
    (case Synchronized.value name_index_answer of
      SOME (syn', b) => if Syntax.eq_syntax (syn, syn') then b else ask ()
    | NONE => ask ())
  end;

(*a row that can match an application of its head to m arguments, with the number of arguments
  that its pattern takes: an infix's row with more arguments than the operation has gives its
  section, the missing operands being the last arguments of the pattern*)
fun fitting thy m (r as {pattern, slots, key, structure_var, concepts}: row) =
  let val (ph, pargs) = strip_comb pattern; val j = length pargs in
    if j <= m then SOME (r, j)
    else
      let val missing = j - m in
        if missing <= length slots andalso
          (case the_key thy key of [Term_Slot, Delimiter _, Term_Slot] => true | _ => false) andalso
          eq_list (op aconv) (drop m pargs, drop (length slots - missing) slots)
        then
          SOME ({pattern = Term.list_comb (ph, take m pargs), key = key,
            slots = take (length slots - missing) slots, structure_var = structure_var,
            concepts = concepts}, m)
        else NONE
      end
  end;

(*where the row matches u: the instantiation, with the row's slots and structure variable, their
  variables apart from those of u*)
fun match_row thy ({pattern, slots, structure_var, ...}: row) u =
  let val shift = Logic.incr_indexes ([], Int.max (Term.maxidx_of_term u, 0) + 1) in
    try (Pattern.match thy (shift pattern, u)) (Vartab.empty, Vartab.empty)
    |> Option.map (fn env => (env, map shift slots, Option.map shift structure_var))
  end;

(*the rows of the printing table that can match an application of c to m arguments, each with
  the number of arguments its pattern takes*)
fun rows_at thy rows c m = these (Symtab.lookup rows c) |> map_filter (fitting thy m);

(*f on the body of the abstraction opened at a free variable v, fresh for used and the body,
  abstracted again: printing matches patterns on terms without loose bound variables*)
fun under_abs used f (x, T, b) =
  let
    val (y, _) = Name.variant x (Term.declare_free_names b used);
    val v = Free (y, T);
  in Abs (x, T, abstract_over (v, f v (Term.subst_bound (v, b)))) end;

(*the text as printing leaves it to the step (P1.1 (一)), before the forms are chosen: every
  operation that a row matches as if it folded into notation, whose structure and head the step
  does not read; there a dummy head applied to what every row that matches it takes as operands*)
fun visible ctxt rows t =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun vis (Abs abs) = under_abs (Variable.names_of ctxt) (K vis) abs
      | vis u =
          (case strip_comb u of
            (h as Const (c, _), args) =>
              let
                fun operands (r, j) =
                  match_row thy r (Term.list_comb (h, take j args))
                  |> Option.map (fn (env, slots, _) => map (Envir.subst_term env) slots @ drop j args);
              in
                (case map_filter operands (rows_at thy rows c (length args)) of
                  [] => Term.list_comb (h, map vis args)
                | uss as us :: _ => Term.list_comb (Term.dummy, map vis (fold (inter (op aconv)) uss us)))
              end
          | (h, args) => Term.list_comb (case h of Abs _ => vis h | _ => h, map vis args));
  in vis t end;

(*an entry with the key found on a structure (structure_entries, entries_by_type), as a
  candidate*)
fun typed_candidate (term, c, e, _) : candidate =
  {term = term, source = NONE, concept = SOME c, entry = e, from = K "", wrapped = NONE};

(*The written forms of the operation u that a row matches and that read back as u, with their
  ranks (6.4 "打印" steps 2 and 3): first the form without a structure, if reading the key here
  at u's own type gives u; else the forms with a structure k\<^bsub>K\<^esub> or k\<^bsub>C K\<^esub>, K the structure of the row
  or a term below major views on it.  A form that leaves out views directly above K is printed
  only where the printed text gives K's concept (known, P1.1 (一)), or where C is a concept of
  K's own type (P1.1 (二)).  In a written structure (in_structure) a form is printed only where
  reading substitutes it on the spot (8.4).  By type, where the types of K's variables do not fix
  its type, k\<^bsub>K\<^esub> also needs one candidate (as_one) at the type that reading infers for K
  alone (one_alone K key, 8.4).  What the type has of its own is written only with the symbol
  that original_notation gives for u's head, else Isabelle prints it (8.4, OS 2.8).  Each form
  gives a head for the arguments from the walk that prints its structure, applied only to
  the form chosen: a trigger, or u's own head where the form without a structure reads back as
  what the type has of its own and its print AST translation (original_ast_tr') writes the key
  (printed_symbol, 8.4).
  At a position that asks bool (at_bool: the operands after u), the candidates are as reading has
  them there (5.10), each term wrapped by wrapped m (wrapped_term without copies, m operands).*)
fun forms_of ctxt sources one_alone wrapped bound_names known in_structure notation at_bool
    (row: row) u =
  let
    val thy = Proof_Context.theory_of ctxt;
    val {key, pattern, structure_var, concepts, ...} = row;
    val show = Config.get ctxt Concept_View_Step.show_concepts;
    (*Isabelle prints u's head by itself, in a notation that is on no symbol or by its name, which
      comes where the form without a structure would: after those of the sources, before every
      form with an index*)
    val by_isabelle = (notation = By_Isabelle);
    (*whether the key may write what the type has of its own*)
    val own_written =
      (case notation of
        Not_Original => true
      | By_Isabelle => false
      | By_Symbol name => name = key orelse not (is_symbol_key key));
    (*the row of an original constant; an entry that reads as the constant has its own row*)
    val is_original = null concepts andalso is_none structure_var;
  in
    (case if is_original andalso not own_written then NONE else match_row thy row u of
      NONE => []
    | SOME (env, slots', R') =>
        let
          val args = map (Envir.subst_term env) slots';
          val op_type = map fastype_of args ---> fastype_of u;
          (*the chosen candidate t at u's type, closed over a structure written s as reading
            closes it: s occurs in t as in u, since t reads back as u*)
          fun closed (Explicit_Form s) t = Term.lambda s t
            | closed _ t = t;
          (*at a position that asks bool, the candidates as reading has them there
            (bool_candidates), where printed text writes no types*)
          val as_asked =
            (case at_bool of
              SOME more => map (prop_candidate (wrapped (length args + length more)))
            | NONE => I);
          (*the candidate chosen, where it reads back as u in the form, a wrapped one with the
            operands after u; what the type has of its own only where own_written; in a written
            structure only where reading substitutes it on the spot (5.3 d).  Printing sources
            have no copies.*)
          fun reads_back form cands0 =
            let val cands = as_asked cands0 in
              (case reading_at thy key cands op_type of
                SOME (t, g) =>
                  let val after = if is_some (#wrapped g) then the at_bool else [] in
                    if (is_some (#concept g) orelse own_written) andalso
                      Envir.beta_norm (Term.list_comb (t, args @ after)) aconv
                        Term.list_comb (u, after) andalso
                      (not in_structure orelse
                        on_the_spot form false 0 (length args) (as_one cands) (closed form t))
                    then SOME g else NONE
                  end
              | NONE => NONE)
            end;
          (*the place of the chosen candidate's entry in the table of its concept (step 2)*)
          fun place_of (g: candidate) =
            the_default no_place (Option.mapPartial (AList.lookup (op =) concepts) (#concept g));
          val symbol_rank = if is_symbol_key key then 0 else 1;
          (*what the type has of its own stays itself where its print AST translation
            (original_ast_tr') writes this key (printed_symbol, 8.4)*)
          fun implicit (g: candidate) =
            let val h = head_of u in
              if is_none (#concept g) andalso
                printed_symbol thy notation (fastype_of h) = SOME key
              then h else trigger_of key op_type Implicit_Form
            end;
          val bare =
            if not (show andalso is_some R') andalso
              (is_symbol_key key orelse bare_name_possible ctxt bound_names key)
            then
              (case reads_back Implicit_Form (#1 (bare_candidates ctxt sources key)) of
                SOME g =>
                  [(([0, the_default 1000 (#source g), 0, symbol_rank], ("", place_of g)),
                    (K (implicit g), args))]
              | NONE => [])
            else [];
          (*the structure of the row, and the terms below major views on it*)
          fun below s =
            s :: (case s of Const (c, _) $ s' => if is_some (Concept_Type.major_view thy c) then below s' else [] | _ => []);
          (*k\<^sub>\<emptyset>, for a symbol: what the type has of its own, after the structures of
            the sources and before the others, as it leaves no structure*)
          fun emptyset () =
            if emptyset_writable ctxt key then
              (case reads_back Emptyset_Index (symbol_own ctxt key) of
                SOME _ =>
                  [(([1, 1, 0, symbol_rank], ("", no_place)),
                    (K (trigger_of key op_type Emptyset_Index), args))]
              | NONE => [])
            else [];
          (*a structure pattern that the match leaves with variables, as that of an instance's
            entry that does not take the ambient structure, cannot be written (P4)*)
          fun explicit () =
            (case R' of
              NONE => []
            | SOME R =>
                let val s = Envir.subst_term env R in
                if exists (fn (xi, _) => not (Vartab.defined (#2 env) xi)) (Term.add_vars R []) orelse
                  glued ctxt key (if is_symbol_key key then ["\<^bsub>"] else ["", "\<^bsub>"]) orelse
                  not (is_symbol_key key orelse name_index_in_grammar ctxt)
                then []
                else
                let
                  val view_in_row =
                    Term.exists_subterm (fn Const (c, _) $ x =>
                        x aconv the structure_var andalso is_some (Concept_Type.major_view thy c)
                      | _ => false) pattern;
                  (*the head of k\<^bsub>w\<^esub>, w the structure as the walk of the term
                    prints it (8.4)*)
                  fun explicit_trigger w = trigger_of key op_type (Explicit_Form w);
                  fun same_sources K =
                    sources |> filter (fn {structure_term, ...} => same_structure thy (K, written_structure structure_term));
                  fun name_of K = (case head_of K of Const (c, _) => c | Free (x, _) => x | _ => "");
                  fun plain K =
                    let
                      val omitted = not (K aconv s) orelse view_in_row;
                      val srcs = same_sources K;
                      (*where no source on K has the key, reading goes on by type and printing
                        offers k\<^bsub>C K\<^esub> only, the form of B10's candidate lines; where
                        only an instance's table has it, the candidates are those of reading by
                        type, at K's actual type*)
                      fun by_type () = (map typed_candidate (entries_by_type ctxt key K), true);
                      val (cands, reading_by_type) =
                        if null srcs then by_type ()
                        else
                          (case #1 (candidates_of_sources ctxt srcs key) of
                            [] => ([], false)
                          | cs => if read_by_type thy cs then by_type () else (cs, false));
                    in
                      if omitted andalso not (known K) then []
                      else
                        (case reads_back (Explicit_Form K) cands of
                          SOME g =>
                            if reading_by_type andalso not (one_alone K key) then []
                            else
                              [(([1, if null srcs then 1 else 0, size_of_term K * 2, symbol_rank],
                                 (name_of K, place_of g)),
                                (fn walk => explicit_trigger (walk K), args))]
                        | NONE => [])
                    end;
                  (*C, the first of the row's concepts by which it reads back (P1.1): one of K's own
                    type, or one above it where the text gives K's concept*)
                  fun with_concept K =
                    let
                      val T = fastype_of K;
                      fun with_C C =
                        let val scheme = Logic.varifyT_global (#scheme (Concept_Type.the_info thy C)) in
                          if not (can (Sign.typ_match thy (scheme, T)) Vartab.empty orelse known K) then NONE
                          else
                            (*as reading takes C K: K under the views up to the owner of C*)
                            the_default K (Concept_Type.under_views_to thy (owner_of thy C) K)
                            |> structure_entries ctxt key [C]
                            |> map typed_candidate
                            |> reads_back (Explicit_Form K)
                            |> Option.map (fn g =>
                              (([1, 1, size_of_term K * 2 + 1, symbol_rank], (name_of K, place_of g)),
                               (fn walk => explicit_trigger (printed_concept_fact ctxt C (walk K)),
                                args)))
                        end;
                    in the_list (get_first (with_C o #1) concepts) end;
                  fun forms K = plain K @ with_concept K;
                in
                  if show then (if view_in_row then [] else forms s)
                  else maps forms (below s)
                end
                end);
        in
          if not (null bare) then bare
          else if by_isabelle then []
          else emptyset () @ explicit ()
        end)
  end;

(* the sources where a term is printed (ruling 10) *)

(*what a context carries: the marks of the current proof block; those of the statement being
  checked, or else the command's brackets and the marks of the statement parsed so far
  (parsed_sources); the outer marks; the structures of the block*)
fun sources ctxt : source list =
  let
    val statement =
      (case Statement_Sources.get ctxt of
        SOME (Read srcs) => srcs
      | SOME (Parsed srcs) => Lazy.force srcs
      | NONE => parsed_sources ctxt);
  in merge_sources (Proof_Context.theory_of ctxt) (in_level_order (context_sources ctxt) statement) end;

(*The sources for printing t: each copy typed, at the type of its variable in the structure,
  which the types of the copies typed instantiate.  A variable by its type in t, else its
  declared type, else that type; another term by a stand-in variable of that type, which wins
  every reading it fits and so blocks exactly the forms that the copy would capture.*)
fun printing_sources ctxt t =
  let
    val thy = Proof_Context.theory_of ctxt;
    val frees = Term.add_frees t [];
    val used = Unsynchronized.ref (Variable.names_of ctxt |> fold (Name.declare o #1) frees);
    fun stand_in T =
      let val (x, used') = Name.variant "S" (! used) in used := used'; Free (x, T) end;
    fun typed (source as {structure_term = {term, copies}, concepts, origin}: source) : source =
      if null copies then source
      else
        let
          fun atom (v, k) (tyenv, maxidx) =
            let
              val V = Envir.norm_type tyenv (fastype_of v);
              val a =
                (case strip_position k of
                  Free (x, _) =>
                    (case AList.lookup (op =) frees x of
                      SOME T => Free (x, T)
                    | NONE =>
                        let val T = written_type ctxt x
                        in Free (x, if Concept_Type.has_dummy T then V else T) end)
                | _ => stand_in V);
            in
              (case try (Sign.typ_unify thy (V, fastype_of a)) (tyenv, maxidx) of
                SOME env => ((v, a), env)
              | NONE => ((v, stand_in V), (tyenv, maxidx)))
            end;
          (*the structure's own term, where it stands for a copy (link, 5.5), stays: it is a term
            of the text*)
          val (atoms, (tyenv, _)) =
            fold_map atom (filter (is_Free o #1) copies) (Vartab.empty, Term.maxidx_of_term term);
          val term' = Term.map_types (Envir.norm_type tyenv) (Term.subst_free atoms term);
        in {structure_term = typed_structure term', concepts = concepts, origin = origin} end;
  in map typed (sources ctxt) end;



(* the uncheck *)

(*the rows that printing folds by: those of the header being read, else the theory's*)
fun printing_rows ctxt =
  (case Reading_Header.get ctxt of
    SOME {rows, ...} => Lazy.force rows
  | NONE => printing_table (Proof_Context.theory_of ctxt));

(*Each operation that reads back as itself in some written form takes the head of the best form
  (forms_of); one with none stays as it is, but an original constant that would be written with a
  symbol prints by its name (8.4).  The structure written in that form is walked as the rest of
  the term, once, and there a form is printed only where reading substitutes it on the spot
  (8.4).  Bound variables are opened while walking, so that patterns match.*)
fun fold_notation ctxt rows t =
  (*no head constant of any row in t: nothing to fold (P1.1)*)
  if not (Term.exists_Const (fn (c, _) => Symtab.defined rows c) t) then t
  else fold_rows ctxt rows t
and fold_rows ctxt rows t =
  let
    val thy = Proof_Context.theory_of ctxt;
    val sources = printing_sources ctxt t;
    (*one_alone K key: the condition of forms_of on k\<^bsub>K\<^esub> by type (8.4), true where K's
      variables fix its type; once per structure and key of t*)
    val one_alone =
      Termtab.apply_unsynchronized_cache (fn S =>
        if fixed_by_variables ctxt S then K true
        else
          (case structure_alone ctxt S of
            NONE => K false
          | SOME S' =>
              Symtab.apply_unsynchronized_cache (fn key =>
                length (as_one (map typed_candidate (entries_by_type ctxt key S'))) = 1)));
    (*wrapped m: wrapped_term after m operands, without copies; once per m and candidate term*)
    val wrapped =
      Inttab.apply_unsynchronized_cache (fn m =>
        Termtab.apply_unsynchronized_cache (wrapped_term thy 0 m));
    val notation_of = original_notation ctxt;
    (*an opened bound variable is apart from the frees that forms compare it with: those of t and
      of the sources, which keep a statement's undeclared frees and the stand-ins*)
    val used =
      Variable.names_of ctxt
      |> Term.declare_free_names t
      |> fold (fn {structure_term = {term, ...}, ...}: source => Term.declare_free_names term)
        sources;
    fun names (Abs (x, _, b)) = insert (op =) x o names b
      | names (u $ v) = names u o names v
      | names _ = I;
    val bound_names = names t [];
    (*the type that reading the printed text asks at argument i of h (5.10): none at an opened
      bound variable, a free that used does not declare*)
    fun own_type (h as Free (x, _)) i =
          if Name.is_declared used x then Concept_View_Step.print_asked_type ctxt h i else NONE
      | own_type h i = Concept_View_Step.print_asked_type ctxt h i;
    (*P1.1 (一) on the text u: the text is made only where a form asks about a variable*)
    fun known_in u = Concept_View_Step.printing_known ctxt (fn () => visible ctxt rows u);
    (*in_structure: u is in the structure written in a form chosen; asked: the type that reading
      the printed text asks at u's position (5.10, 8.1)*)
    fun walk in_structure known asked (Abs abs) =
          under_abs used (fn v => fn b =>
            (*the bound variable by the asks in its body*)
            let val known_v = known_in b in
              walk in_structure (fn K => if K aconv v then known_v K else known K)
                (body_asks asked) b
            end) abs
      | walk in_structure known asked u =
          let
            val walk_here = walk in_structure known asks_nothing;
            (*the arguments of h as printed, each at what its own type asks there*)
            fun walk_asked h args =
              map2 (walk in_structure known) (asked_types own_type asks_nothing h args) args;
          in
            (case strip_comb u of
              (h as Const (c, T), args) =>
                let
                  val notation = notation_of c (length args);
                  (*every form that reads back; the best by its rank (6.4 "打印" steps 2 and 3)*)
                  val forms =
                    (case rows_at thy rows c (length args) of
                      [] => []
                    | rs =>
                        let val at_bool = asks_bool asked in
                          rs |> maps (fn (r, j) =>
                            forms_of ctxt sources one_alone wrapped bound_names known in_structure
                              notation (if at_bool then SOME (drop j args) else NONE) r
                              (Term.list_comb (h, take j args))
                            |> map (fn (rank, (head, slot_args)) => (rank, (head, slot_args, j))))
                        end);
                  val rank_ord = prod_ord (list_ord int_ord) (prod_ord string_ord int_ord);
                in
                  (case sort (rank_ord o apply2 #1) forms of
                    (_, (head, slot_args, j)) :: _ =>
                      (*the structure of the chosen form alone is walked*)
                      Term.list_comb (head (walk true known asks_nothing),
                        map walk_here slot_args @ map walk_here (drop j args))
                  | [] => Term.list_comb (by_name thy notation T h, walk_asked h args))
                end
            | (h as Abs _, args) =>
                (*one that the printer contracts (Syntax_Trans.eta_contract) is printed as its
                  contraction, so walked as it*)
                (case h |> Config.get ctxt Syntax_Trans.eta_contract ? Envir.eta_contract of
                  Abs _ => Term.list_comb (walk_here h, walk_asked h args)
                | c => walk in_structure known asked (Term.list_comb (c, args)))
            | (h, args) => Term.list_comb (h, walk_asked h args))
          end;
  in walk false (known_in t) asks_nothing t end;

(*The last step of printing (7.3): a stack of two or more views of major parents, each view
  constant typed, prints as its composite name; where the whole stack has none, the stack below
  its outermost view is tried.  A hidden view ends a stack.  Not where abbreviations do not
  print, nor in abbreviation mode.*)
fun fold_composite_names ctxt t =
  if not (Config.get ctxt Proof_Context.show_abbrevs) orelse Proof_Context.abbrev_mode ctxt then t
  else
    let
      val thy = Proof_Context.theory_of ctxt;
      fun typed (Const (_, Type ("fun", _))) = true
        | typed _ = false;
      fun walk u =
        (case Concept_Type.strip_major_views thy u of
          (vs as v :: _ :: _, s) =>
            let
              val w = List.last vs;
              val name =
                Long_Name.qualify (the (Concept_Type.major_view thy (dest_Const_name v)))
                  (Long_Name.base_name (dest_Const_name w));
            in
              if forall typed vs andalso Concept_Type.is_composite_name thy name
              then Const (name, domain_type (fastype_of v) --> range_type (fastype_of w)) $ walk s
              else walk_args u
            end
        | _ => walk_args u)
      and walk_args (Abs (x, T, b)) = Abs (x, T, walk b)
        | walk_args (f $ a) = walk f $ walk a
        | walk_args a = a;
    in walk t end;

(*the stage-2 uncheck: placeholders print as what the user wrote; operations fold back*)
fun uncheck ctxt ts =
  let
    val thy = Proof_Context.theory_of ctxt;
    val table = Placeholders.get ctxt;
    val folds = Config.get ctxt folding;
    val rows = if folds then printing_rows ctxt else Symtab.empty;
    val ts' =
      if Vartab.is_empty table then ts
      else
        let
          fun as_trigger t =
            (case strip_comb t of
              (Var (xi, T), args) =>
                (case Vartab.lookup table xi of
                  SOME {key, copies, copies_written, form, ...} =>
                    let
                      (*the operator of a type error lacks its copies: they print as written
                        (5.8)*)
                      val (cps, rest) =
                        chop copies (map as_trigger (args @ drop (length args) copies_written));
                      val U = funpow copies range_type T;
                      (*the structure with its copies as inferred*)
                      val form' = map_form (fn (_, put, _) => put (hd cps)) form;
                    in Term.list_comb (trigger_of key U form', rest) end
                | NONE => Term.list_comb (Var (xi, T), map as_trigger args))
            | (Abs (x, T, b), args) => Term.list_comb (Abs (x, T, as_trigger b), map as_trigger args)
            | (h, args) => Term.list_comb (h, map as_trigger args));
        in map as_trigger ts end;
    (*a trigger, a hidden view or a composite name: this function's own output (P1.5 item 1;
      checked terms hold no composite name, which reading expands)*)
    val own_output =
      exists (Term.exists_Const (fn (c, _) =>
        c = trigger_head orelse c = \<^const_name>\<open>hidden_view\<close> orelse
          Concept_Type.is_composite_name thy c));
    (*what the steps below look for: the head of a row, where folding is on (fold_notation), and
      the view of a major parent (hide, fold_composite_names).  Without them and without
      placeholders nothing changes: the steps leave the terms as they are, and own output stays
      as it is; one walk decides*)
    val looked_for =
      exists (Term.exists_Const (fn (c, _) =>
        Symtab.defined rows c orelse is_some (Concept_Type.major_view thy c)));
  in
    if Vartab.is_empty table andalso not (looked_for ts) then ts
    (*own output stays as it is; where it comes only from placeholders, which print as written,
      nothing folds, and an original constant prints by its name (8.4), so a library's print
      translation on it (\<forall>x\<le>y. P) does not apply there*)
    else if own_output ts' then
      ts' |> (folds andalso not (own_output ts)) ? map (originals_by_name ctxt)
    else
      ts'
      |> folds ? map (fold_notation ctxt rows)
      |> map (Concept_View_Step.hide ctxt)
      |> map (fold_composite_names ctxt)
  end;


(* the print translation (P1.4): the inverse of the parse translations *)

(*the key's template in the form, applied to the arguments of the trigger*)
fun form_tr' ctxt key form args =
  if is_symbol_key key then
    let
      val k = the_key (Proof_Context.theory_of ctxt) key;
      val index =
        (case form of
          Implicit_Form => Syntax.const "_concept_noindex"
        | Emptyset_Index => Syntax.const "_concept_original"
        | Explicit_Form s => Syntax.const "_concept_index" $ s);
      val n_slots = length (filter_out is_delimiter k);
      fun applied operands = Term.list_comb (Syntax.const key, with_index k index operands);
    in
      if is_binder_key k then
        (case args of
          Abs abs :: more =>
            let val (x, body) = Syntax_Trans.atomic_abs_tr' ctxt abs
            in applied (x :: body :: more) end
        | _ => raise Match)
      else if length args >= n_slots then applied args
      else
        (case k of
          [Term_Slot, Delimiter _, Term_Slot] => applied args
        | _ =>
            (*operands of a template that binds nothing, taken by the printer's
              eta-contraction: bound variables of _abs (P1.3)*)
            let
              val xs =
                Syntax_Trans.variant_bounds ctxt (applied args)
                  (replicate (n_slots - length args) ("x", dummyT));
            in
              fold_rev (fn x => fn u => Syntax.const "_abs" $ Syntax_Trans.mark_bound_abs x $ u) xs
                (applied (args @ map Syntax_Trans.mark_bound_body xs))
            end)
    end
  else
    (*a name never prints with the \<emptyset> index (6.4 "打印" step 4)*)
    (case form of
      Implicit_Form => Term.list_comb (Syntax.free key, args)
    | Emptyset_Index => raise Match
    | Explicit_Form s => Term.list_comb (Syntax.const "_concept_name_index" $ Syntax.free key $ s, args));

(*the constant of a body that prints it by its name (by_name), its name marked to print so, out
  of reach of its translations*)
fun by_name_constant (Const (m, _) $ Const (c, T)) =
      if m = Lexicon.mark_const concept_by_name
      then SOME (Const (Lexicon.mark_extern c, T)) else NONE
  | by_name_constant _ = NONE;

fun notation_tr' ctxt (Abs (x, _, body) :: args) =
      (case by_name_constant body of
        SOME c => Term.list_comb (c, args)
      | NONE => form_tr' ctxt (payload_key x) (form_of_body body) args)
  | notation_tr' _ _ = raise Match;



(** the list of notations (8.7) **)

(*a candidate with the copies in their places, each at its type there; "_" for one that cannot be
  typed alone, or has an occurrence that types have not decided*)
fun place_copies ctxt copies (cand as {term, wrapped, ...}: candidate) : candidate =
  let
    val ctxt' = Proof_Context.set_mode Proof_Context.mode_schematic ctxt;
    fun typed (u, T) =
      (case strip_position u of
        Free (x, _) => Free (x, T)
      | _ =>
          (if Term.exists_subterm is_placeholder u then NONE
           else try (the_single o Type_Infer_Context.infer_types ctxt') [Type.constraint T u])
          |> the_default (Term.dummy_pattern T));
    val args = map typed (copies ~~ take (length copies) (binder_types (fastype_of term)));
  in with_term (Term.betapplys (term, args)) wrapped cand end;

(*For each key that a source gives here (names only with names), the candidates of reading it
  here in their order; a key whose only candidate is what the type has of its own is left out.
  Symbols first, by the delimiters of their templates, then names in alphabetical order.*)
fun notations ctxt {names} =
  let
    val thy = Proof_Context.theory_of ctxt;
    val srcs = sources ctxt;
    (*an instance gives entries only on a structure in which the head of its instance term occurs:
      its own constant, or that of the member that it continues*)
    val consts = fold (Term.add_const_names o #term o #structure_term) srcs [];
    fun occurs (_, {instance_term, ...}: instance_entry) =
      (case head_of instance_term of Const (c, _) => member (op =) consts c | _ => true);
    val instance_keys =
      Symtab.keys (Instance_Entries.get thy) |> filter (exists occurs o instances_with_key thy);
    val keys =
      if null srcs then []
      else
        distinct (op =)
          (maps (fn {concepts, ...}: source => maps (map #key o table_in ctxt) concepts) srcs @
            instance_keys)
        |> filter (fn key => names orelse is_symbol_key key);
    fun listed key =
      let val (cands, copies) = bare_candidates ctxt srcs key in
        if exists (is_some o #concept) cands
        then SOME (key, map (place_copies ctxt copies) cands) else NONE
      end;
    val (symbols, others) = List.partition (is_symbol_key o #1) (map_filter listed keys);
    fun delimiters key = implode (map_filter (fn Delimiter d => SOME d | _ => NONE) (the_key thy key));
  in sort (string_ord o apply2 (delimiters o #1)) symbols @ sort (string_ord o apply2 #1) others end;

(*The lines of a key with its candidates in the list: one candidate on one line, key, type and
  term; else the key on a line of its own, and each candidate on its own line below, the arrows
  aligned.  Terms in the stock form, the key excluded, so that a name's own reading prints with
  its long name; no term binding folded in.  What the type has of its own follows again where
  k\<^sub>\<emptyset> can be written, under the annotation with \<^sub>\<emptyset>: what reading k\<^sub>\<emptyset> gives (8.7).*)
fun key_lines ctxt (key, cands) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val stock =
      ctxt
      |> Config.put folding false
      |> Config.put Show_Term_Bindings.show_term_bindings false;
    val arrow = "  \<leadsto>  ";
    val key_text = if is_symbol_key key then annotation (#template (the (registration thy key))) else key;
    val ctxt' = if is_symbol_key key then stock else Proof_Context.exclude_consts (Symset.make [key]) stock;
    fun item ({term, ...}: candidate) =
      (string_of_type ctxt' {sorts = false} (fastype_of term), line_of_term ctxt' term);
    fun lines text [(T, t)] = [text ^ "    " ^ T ^ arrow ^ t]
      | lines text items =
          let val w = fold (Integer.max o width o #1) items 0
          in text :: map (fn (T, t) => "  " ^ pad w T ^ arrow ^ t) items end;
    val items = map item cands;
    val own =
      if emptyset_writable ctxt key then
        map_filter (fn ({concept = NONE, ...}: candidate, i) => SOME i | _ => NONE) (cands ~~ items)
      else [];
  in
    lines key_text items @
    (if null own then [] else lines (key_annotation_with thy Emptyset_Index key cartouche) own)
  end;

(*The block's term abbreviations (+ abbrevs), each where the context still binds its name to the
  block's term, by the name as written.  The block binds them as Variable.bind_abbrev does,
  closed.*)
fun abbrevs ctxt =
  let
    val binds = Variable.binds_of ctxt;
    fun bound (xi, t) =
      (case Vartab.lookup binds xi of
        SOME (_, u) => u aconv Term.close_schematic_term t
      | NONE => false);
  in
    filter bound (Concept_Package.block_abbrevs ctxt)
    |> map (fn b => (Term.string_of_vname (#1 b), b))
    |> sort (string_ord o apply2 #1) |> map #2
  end;

(*The lines of the given term abbreviations: "abbrevs" before the first, the others aligned under
  its name; each term as it prints here, on one line, no term binding folded in; a line break of
  the printed term itself indented to where the term starts*)
fun abbrevs_lines _ [] = []
  | abbrevs_lines ctxt bs =
      let
        val ctxt' = Config.put Show_Term_Bindings.show_term_bindings false ctxt;
        val keyword = "abbrevs ";
        fun line (i, (xi, t)) =
          let
            val head =
              (if i = 0 then keyword else Symbol.spaces (size keyword)) ^
                Term.string_of_vname xi ^ " = ";
          in
            (case split_lines (line_of_term ctxt' t) of
              [l] => head ^ l
            | ls => head ^ space_implode ("\n" ^ Symbol.spaces (width head)) ls)
          end;
      in map_index line bs end;

(*the lines of the list: the keys', then the block's term abbreviations*)
fun notation_lines ctxt names =
  maps (key_lines ctxt) (notations ctxt names) @ abbrevs_lines ctxt (abbrevs ctxt);

(*what print_concept_notations prints (12.7 where there is nothing to list)*)
fun notations_text ctxt {names} =
  (case notation_lines ctxt {names = names} of
    [] =>
      if not names andalso not (null (notations ctxt {names = true})) then
        "No concept symbols in this context. You may want to use \"print_concept_notations!\" " ^
          "to print the names of components, definitions and instances"
      else "No concept notations in this context"
  | lines => cat_lines lines);

(*the list where a context begins with new implicit structures: only in interactive mode, and
  where the context is visible.  Some commands declare the variables of a mark after they have
  added it*)
fun automatic_lines ctxt =
  if Interactive.enabled () andalso Context_Position.is_visible ctxt then
    let val {block, ...} = Proof_Context.marks_of ctxt
    in notation_lines (fold (Variable.declare_term o #term) block ctxt) {names = false} end
  else [];

fun print_automatic_lines ctxt =
  (case automatic_lines ctxt of [] => () | lines => writeln (cat_lines lines));

(*with a name, what context <name> begin prints there; nothing where the command's bracket has
  printed the same lines*)
val _ =
  Outer_Syntax.command \<^command_keyword>\<open>print_concept_notations\<close>
    "print the notations of concepts in this context"
    (Parse.opt_bang -- Scan.option Parse.name_position >> (fn (names, target) =>
      Toplevel.keep (fn state =>
        let
          val ctxt = Toplevel.context_of state;
          val ctxt' =
            (case target of
              NONE => ctxt
            | SOME name => Target_Context.context_begin_named_cmd [] name (Proof_Context.theory_of ctxt));
          val printed =
            not names andalso is_none target andalso
              not (null (Proof_Context.bracket_of ctxt)) andalso not (null (automatic_lines ctxt));
        in if printed then () else writeln (notations_text ctxt' {names = names}) end)));


(** what the commands hand over **)

(*the symbols of the fields of each concept, in the order of its header: each field's name with
  the key of its template.  Its header registers them before its type exists; its declaration
  binds them (declared)*)
structure Pending_Symbols = Theory_Data
(
  type T = (string * string) list Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.merge (K true);
);

(*the concept's own fields and qualifiers, before its type exists
  (concept_D_header_steps_interface_2026-12-13.md (i)): their names are keys, so that its header
  is parsed with them; the mixfix of a field registers its template, and its symbol waits for
  the declaration.  No check (6.16): what a header brings is not checked where it is declared
  (CONCEPT_DESIGN_D_NOTATION.md 3.7)*)
fun header_symbols {concept, fields, qualifiers} thy =
  let
    fun register (b, T, mx) thy =
      let
        val x = Binding.name_of b;
        val (registered as {key, ...}, thy') =
          register_template (Proof_Context.init_global thy) {name = x, typ = T, mixfix = mx} thy;
        val ignored =
          ignored_registration registered |> Option.map (rpair ("of the component " ^ quote x));
      in (((x, key), ignored), thy') end;
    val (symbols, thy') =
      thy
      |> fold (add_name_key o Binding.name_of) (qualifiers @ map (fn (b, _, _) => b) fields)
      |> fold_map register (filter_out (fn (_, _, mx) => Mixfix.is_empty mx) fields);
    val _ = Option.app warning (declaration_warning_text (map_filter #2 symbols));
  in Pending_Symbols.map (Symtab.update (concept, map #1 symbols)) thy' end;

(*what a concept declares itself as it is declared, in the order of their build positions: its
  components and the qualifiers of its views, then the symbols of its fields, after every name;
  each with its term over \<S>*)
fun own_declarations thy name =
  let
    val {S, substitution, ...} = Concept_Type.header_context thy name;
    val S' = structure_of thy name;
    val components = substitution |> map_filter (fn (_, t) =>
      (case t of
        Const (c, _) $ s =>
          if s aconv S andalso Long_Name.qualifier c = name andalso Concept_Type.is_field thy c
          then SOME {key = Long_Name.base_name c, term = Term.subst_free [(S, S')] t}
          else NONE
      | _ => NONE));
    val qualifiers = #views (Concept_Type.the_info thy name) |> map_filter
      (fn {name = view, qualifier = SOME q, ...} =>
          SOME {key = q, term = Concept_Type.apply_views thy [view] S'}
        | _ => NONE);
    val symbols =
      these (Symtab.lookup (Pending_Symbols.get thy) name) |> map (fn (x, key) =>
        {key = key,
         term = the (get_first (fn {key = y, term} => if y = x then SOME term else NONE) components)});
  in components @ qualifiers @ symbols end;

(*a concept is declared: its components and the qualifiers of its views are names of its own,
  the symbols of its fields symbols of its own*)
fun declared name thy =
  let
    (*no check (6.16): a concept with a component or a qualifier has a type of its own, and no
      concept below it exists yet*)
    fun bind {key, term} = declare_own {concept = name, key = key, term = term};
  in
    (*every concept has its place in the data, so that a declaration is a new value of them
      (Theory_Cache): the type layer writes a concept only before this*)
    thy
    |> Own_Entries.map (Symtab.default (name, []))
    |> fold bind (own_declarations thy name)
  end;


(* the header being read (CONCEPT_DESIGN_D_NOTATION.md 6) *)

(*the own entries of a concept before it is declared: those that declared will write, at the
  build positions that it will give them; then pending, the qualifiers of its views that the
  theory does not have yet, each with its term*)
fun header_own thy name pending : own list =
  own_declarations thy name @ pending
  |> map_index (fn (i, {key, term}) =>
    {key = key, term = normal_entry thy name term,
     id = {theory = Context.theory_long_name thy, build = i}});

(*the parent edge to the major parent before the concept is stored, from its type: the one that
  Concept_Package.parent_edges will read from its major component*)
fun major_edge thy name =
  the_list (Concept_Package.edge_of_kind thy (Concept_Package.major_kind thy name));

(*The table of a concept whose header is being read, from what is known of it: its own entries
  and the pending ones (header_own), its major parent and the edges, its views with a qualifier;
  then given the assumptions that say another structure*)
fun header_table thy name {edges, views, pending} =
  let
    val {above, sources} = part_with thy name (major_edge thy name @ edges);
    val own = header_own thy name pending;
  in
    fn others =>
      build_table table thy
        {name = name, own = own, above = above, sources = sources, views = views,
         others = others}
  end;

(*the table of the assumptions of the header of X (6): the edges of class 2 and the views with a
  qualifier; then given the sources of class 4 that a proposition sees*)
fun assumption_table thy X edges =
  header_table thy X {edges = edges, views = qualified_views thy X, pending = []};

(*the context of the where clauses of a view of a header
  (concept_D_header_steps_interface_2026-12-13.md (ii)): the concept is the structure there,
  with the part of its table that the where clauses see; the views before this one, which the
  theory does not have yet, by their variables (CONCEPT_DESIGN_D_NOTATION.md 6)*)
fun where_reading {concept, assumptions, views} ctxt =
  let
    val thy = Proof_Context.theory_of ctxt;
    val edges = map_filter (Option.map #2 o class2 ctxt concept) (flat assumptions);
    val earlier = views |> map (fn (q, P) =>
      let val u = Free (q, the (Variable.default_type ctxt q))
      in (q, u, Concept_Type.parent_at thy P u) end);
    val tbl =
      header_table thy concept
        {edges = edges, views = earlier,
         pending = map (fn (q, u, _) => {key = q, term = u}) earlier} [];
  in put_header concept Where_Right_Side tbl [] ctxt end;

(*6.11 "在 concept 的 header 里": the concepts of the candidates of the trigger at the head of a
  statement, through written types (5.10), that read as concept facts here.  The trigger is read
  on its own under its constraint, its arguments left out, the written types kept around them; a
  structure written at it that cannot be read here, as far as it is known without its copies
  (map_copies), so that the check of the statement alone gives the error*)
fun fact_concepts ctxt e =
  (case dest_typed_trigger_comb e of
    SOME ((constraint, (key, body), args), spine) =>
      let
        val ctxt' = Context_Position.set_visible false ctxt;
        val constrained = (case constraint of SOME c => (fn u => c $ u) | NONE => I);
        fun dummies ts = map (K Term.dummy) ts;
        fun concepts body' =
          let
            val t =
              Term.list_comb (constrained (trigger key body'), dummies args)
              |> put_written_types (map (apsnd dummies) spine)
              |> singleton (prepare_parsed ctxt' #> expand_composite_names ctxt');
            val reading as {table, ...} = start_reading (next_index [t]) Vartab.empty;
            val t' =
              read_text ctxt' (context_env ctxt') NONE reading asks_nothing (term_place 0 t) t;
          in proposition_concepts ctxt' (! table) t' end;
        fun known s = #1 (map_copies ctxt' (fn _ => fn _ => pair Term.dummy) s ());
        val bodies =
          body ::
            (case form_of_body body of
              Explicit_Form s => [body_of_form dummyT (Explicit_Form (known s))]
            | _ => []);
      in the_default [] (get_first (try concepts) bodies) end
  | NONE => []);

(*a statement with a trigger at its head is of class 4 only where some candidate of the trigger
  reads as a concept fact here*)
fun reads_as_fact ctxt e = not (null (fact_concepts ctxt e));

(*12.3: the whole statement e of the assumption b applies the short name of a concept, Isabelle's
  own reading of it, that is also a name, to one structure term: refused (6).  The name is that
  of the table tbl where it has it, else of any concept*)
fun refuse_concept_name ctxt tbl b e =
  (case implicit_trigger e of
    SOME (key, body, [K]) =>
      let
        val thy = Proof_Context.theory_of ctxt;
        val concept =
          type_own ctxt (is_some (carried_variable body)) key |> get_first
            (fn {term = Const (c, _), ...}: candidate =>
                if is_some (Concept_Type.get_info thy c) then SOME c else NONE
              | _ => NONE);
        val owner =
          (case (find_first (fn {key = k, ...}: entry => k = key) tbl, concepts_with_key thy key) of
            (SOME {concept = d, ...}, _) => SOME d
          | (NONE, d :: _) => SOME d
          | (NONE, []) => NONE);
      in
        (case (concept, owner) of
          (SOME c, SOME d) =>
            error ("The assumption " ^ Concept_Package.quoted_name b ^ " applies " ^ quote key ^
              " to " ^ quote (line_of_term ctxt (as_written K)) ^ ", but " ^ quote key ^
              " is both a concept and a name in concept " ^ quote (Long_Name.base_name d) ^
              ". Please write " ^
              quote (line_of_term (Proof_Context.exclude_consts (Symset.make [key]) ctxt)
                (as_written (Const (c, dummyT) $ K))) ^ " for the concept")
        | _ => ())
      end
  | _ => ());

(*The context of the assumptions of a header (concept_D_header_steps_interface_2026-12-13.md
  (iii)): the concept X is the structure there, with its table; the assumptions with those of
  classes 2 and 4 checked.  Each proposition is classified once (header_class).  Class 4 (H1.2):
  each candidate in writing order, checked alone with the table that the earlier ones of class 4
  add to; one that a variable of its for is free in is none, as its for closes it; one with a
  trigger at its head only by 6.11.  A checked one is of class 4 as the stored concept will say
  (structure_fact), its structure term over \<S> a source.  The class that each proposition is
  read as goes into the header record, for header_checked.*)
fun header_reading {concept = X} (ctxt, assumptions) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val {S, substitution, ...} = Concept_Type.header_context thy X;
    val export = Concept_Type.substitute substitution;
    val determined = Term.add_tfreesT (fastype_of S) [];
    val props =
      assumptions |> maps (maps (fn (b, ts) => map (fn t => (b, t, header_class ctxt X t)) ts));
    val class2s = props |> map (fn (_, t, Class2_Candidate) => class2_edge ctxt X t | _ => NONE);
    val table_with_others = assumption_table thy X (map_filter (Option.map #2) class2s);
    val _ =
      let val base = table_with_others [] in
        props |> List.app (fn (b, _, Trigger_Head e) => refuse_concept_name ctxt base b e | _ => ())
      end;
    (*a variable of its for is free in t*)
    fun free_for t = exists (not o Variable.is_fixed ctxt) (Term.add_free_names t []);
    (*the type of K has a type variable that is no type parameter of X (12.3)*)
    fun check_type_variables ctxt' b K =
      (case subtract (op =) determined (Term.add_tfreesT (fastype_of K) []) of
        [] => ()
      | extra =>
          error (cat_lines
            [Concept_Type.extra_type_variables_message (Long_Name.base_name X) extra,
             "The assumption " ^ Concept_Package.quoted_name b ^ " may need " ^
              Undetermined_Types.annotations ctxt' (Undetermined_Types.to_annotate determined K)]));
    fun header_ctxt statement others = put_header X statement (table_with_others others) [] ctxt;
    (*a candidate of class 4 checked alone in ctxt': checked, with its class, where it is of
      class 4; else as it is*)
    fun alone ctxt' b t =
      let val t' = Syntax.check_prop ctxt' t in
        (case structure_fact thy t' of
          SOME (C, K) => (check_type_variables ctxt' b K; (t', SOME (Class4 (C, export K))))
        | NONE => (t, NONE))
      end;
    (*the concept fact of a candidate of class 4 as far as it is known in ctxt': its C K
      (header_class); C e for a trigger e at its head whose candidates give one C (5.10); none
      where a variable of its for is free in it, as its for closes it*)
    fun later_fact ctxt' (_, t, class) =
      if free_for t then NONE
      else
        (case class of
          Class4_Candidate (_, fact) => SOME fact
        | Trigger_Head e => (case fact_concepts ctxt' e of [C] => SOME (C, e) | _ => NONE)
        | _ => NONE);
    (*a candidate e of class 4 checked alone, with the table others, before the propositions later*)
    fun alone_check e others later =
      Alone_Check
       {fact = e, pos = first_pos ctxt e,
        later = Lazy.lazy (fn () =>
          map_filter (later_fact (header_ctxt Header_Assumption others)) later)};
    (*a proposition in writing order: as checked by class 2 or alone, with its class, or as it
      is.  others: the sources of class 4 before it; rest: the propositions from this one on*)
    fun read ((b, t, class), c2) (others, rest) =
      let
        val later = tl rest;
        val (t', read_as) =
          (case c2 of
            SOME (t', edge) => (t', SOME (Class2 edge))
          | NONE =>
              if free_for t then (t, NONE)
              else
                (case class of
                  Class4_Candidate (e, _) =>
                    alone (header_ctxt (alone_check e others later) others) b t
                | Trigger_Head e =>
                    let val ctxt' = header_ctxt (alone_check e others later) others in
                      if reads_as_fact ctxt' e then alone ctxt' b t else (t, NONE)
                    end
                | _ => (t, NONE)));
        val others' = (case read_as of SOME (Class4 fact) => others @ [fact] | _ => others);
      in ((t', read_as), (others', later)) end;
    val ((checked, classes), (others, _)) =
      fold_map read (props ~~ class2s) ([], props) |>> split_list;
    val assumptions' =
      (burrow o burrow) (K checked) (map (map #2) assumptions)
      |> map2 (map2 (fn (b, _) => pair b)) assumptions;
  in (put_header X Header_Assumption (table_with_others others) classes ctxt, assumptions') end;

(*12.3: the header of X refused at the first proposition whose class as read (header_reading)
  is not that of the stored concept (stored_class), with the concept fact that the proposition
  is, printed in the header's context with the table at that proposition, no
  abbreviation folded: in its variables, but for a field with a symbol, which prints by its
  symbol*)
fun header_checked {context = ctxt, concept = X, S, assumptions} () =
  let
    val thy = Proof_Context.theory_of ctxt;
    val {classes, ...} = the (Reading_Header.get ctxt);
    val props = maps (fn (b, ts) => map (pair b) ts) assumptions;
    fun agrees ((_, prop), read_as) = eq_option same_class (stored_class thy S prop, read_as);
  in
    (case chop_prefix agrees (props ~~ classes) of
      (_, []) => ()
    | (earlier, ((b, prop), _) :: _) =>
        let
          val tbl =
            assumption_table thy X (map_filter (fn SOME (Class2 e) => SOME e | _ => NONE) classes)
              (map_filter (fn (_, SOME (Class4 fact)) => SOME fact | _ => NONE) earlier);
          (*the own entries of symbols: a field with a symbol keeps its term, which the symbol
            reads as here; a name here reads as the variable*)
          val symbol_terms =
            tbl |> map_filter (fn {key, term, category = Own, ...} =>
                if is_symbol_key key then SOME term else NONE
              | _ => NONE);
          val {substitution, ...} = Concept_Type.header_context thy X;
          val in_variables =
            Term.subst_free (substitution |> map_filter (fn (x, u) =>
              if member (op aconv) symbol_terms u then NONE else SOME (u, Free (x, fastype_of u))));
          val fact =
            HOLogic.dest_Trueprop (Term.strip_all_body (in_variables prop));
          val print_ctxt =
            put_header X Header_Assumption tbl classes ctxt
            |> Config.put Proof_Context.show_abbrevs false;
        in
          error (cat_lines
            ["The assumption " ^ Concept_Package.quoted_name b ^
              " is read as a concept fact that its text does not show",
             "Please write it as " ^ quote (line_of_term print_ctxt fact)])
        end)
  end;

(*a symbol that a declaration in a block of the concept writes: its template, the checks of
  6.16, the entry; the registration when its template is not the one in force (D15)*)
fun bind_symbol {concept, name, term, mixfix} thy =
  let
    val (registered as {key, ...}, thy') =
      register_template (Proof_Context.init_global thy)
        {name = name, typ = fastype_of term, mixfix = mixfix} thy;
    val _ = check_binding thy' {concept = concept, key = key, term = term};
  in (ignored_registration registered, declare_own {concept = concept, key = key, term = term} thy') end;

(*the name of an instance as texts give it: without the theory ("group.sub")*)
fun instance_text instance = Long_Name.implode (tl (Long_Name.explode instance));

(*6.16 item 3: in the context of an instance, a key that the type of the instance term already
  has a meaning for is not bound to another term: the concepts' part of reading by type, as the
  tables of instances are not checked against each other (11.2 item 11)*)
fun check_instance_binding thy {instance, instance_term = K, key, term} =
  let
    val ctxt = Proof_Context.init_global thy;
    val term = normal_term thy term;
    val symbol = is_symbol_key key;
    val T = fastype_of K;
    val found =
      concept_entries ctxt key (concepts_on thy T) K |> map (fn (t, _, e, _) => (t, e))
      |> filter (fn (t, _) => clashes thy symbol t term);
  in
    (case found of
      [] => ()
    | (t, e) :: _ =>
        error (cat_lines
          [(if symbol then "The notation " ^ quote (written_key thy key) else "The name " ^ quote key) ^
            " is already bound to " ^
            quote (bound_text ctxt t) ^
            " in concept " ^ quote (Long_Name.base_name (#concept e)),
           "The instance context " ^ quote (instance_text instance) ^
            " cannot bind it to another term",
           if symbol then "Please use a different symbol" else "Please use a different name"]))
  end;

(*a symbol for a term in the context of an instance: its template, the check, and the entry in
  the table of the instance; the registration where the priorities in force differ, as
  bind_symbol*)
fun bind_instance_symbol {instance, instance_term, name, term, mixfix} thy =
  let
    val (registered as {key, ...}, thy') =
      register_template (Proof_Context.init_global thy)
        {name = name, typ = fastype_of term, mixfix = mixfix} thy;
    val _ =
      check_instance_binding thy' {instance = instance, instance_term = instance_term, key = key, term = term};
  in
    (ignored_registration registered,
     add_instance_entry instance {key = key, instance_term = instance_term, term = term} thy')
  end;

(*the context of an instance has defined or abbreviated a constant: its short name and its
  symbol go into the table of the instance*)
fun instance_defined instance binding mixfix lhs =
  Local_Theory.background_theory (fn thy =>
    let
      val name = Binding.name_of binding;
      val K = #1 (Concept_Instance.instance_term_and_concept thy instance);
      val _ = check_instance_binding thy {instance = instance, instance_term = K, key = name, term = lhs};
      val thy' = thy |> add_instance_entry instance {key = name, instance_term = K, term = lhs};
    in
      if Mixfix.is_empty mixfix then thy'
      else
        let
          val (ignored, thy'') =
            bind_instance_symbol {instance = instance, instance_term = K, name = name, term = lhs,
              mixfix = mixfix} thy';
          val _ = ignored |> Option.app (fn r =>
            Option.app warning (declaration_warning_text [(r, "of " ^ quote name)]));
        in thy'' end
    end);

(*a block has defined or abbreviated a constant: its short name is a name of the concept, and
  its mixfix annotation gives it a symbol*)
fun concept_defined concept binding mixfix lhs =
  Local_Theory.background_theory (fn thy =>
    let
      val name = Binding.name_of binding;
      val _ = check_binding thy {concept = concept, key = name, term = lhs};
      val thy' =
        thy |> declare_own {concept = concept, key = name, term = lhs};
    in
      if Mixfix.is_empty mixfix then thy'
      else
        let
          val (ignored, thy'') = bind_symbol {concept = concept, name = name, term = lhs, mixfix = mixfix} thy';
          val _ = ignored |> Option.app (fn r =>
            Option.app warning (declaration_warning_text [(r, "of " ^ quote name)]));
        in thy'' end
    end);

fun defined ({whose, binding, mixfix, lhs}: Concept_Package.defined) =
  (case whose of
    Concept_Package.Concept_Block {concept, ...} => concept_defined concept binding mixfix lhs
  | Concept_Package.Instance_Context {instance, ...} => instance_defined instance binding mixfix lhs);

(*6.15: notation in a concept block or an instance context.  Each term is read as a term of the
  block; its symbol goes into the table, never into Isabelle's grammar for the theory.*)
fun block_notation place add (mode as (mode_name, input)) raw_args lthy =
  let
    val pos = Position.thread_data ();
    val (in_place, outside_place, in_places) =
      (case place of
        Concept_Package.In_Concept name =>
          ("concept " ^ quote (Long_Name.base_name name), "the concept", "concept")
      | Concept_Package.In_Instance name =>
          ("the instance context " ^ quote (instance_text name), "the instance context", "instance contexts")
      | Concept_Package.Outside => raise Fail "block_notation");
    val _ =
      if add then ()
      else
        error ("no_notation cannot be used in " ^ in_place ^ Position.here pos ^
          "\nPlease write no_notation outside " ^ outside_place);
    val _ =
      if mode = Syntax.mode_default then ()
      else
        let
          val written_mode =
            "(" ^ space_implode " " ((if mode_name = "" then [] else [mode_name]) @
              (if input then [] else ["output"])) ^ ")";
        in error (quote ("notation " ^ written_mode) ^ Position.here pos ^ " is unsupported in " ^ in_places) end;
    val thy = Proof_Context.theory_of lthy;
    (*the structure of the block: \<S> of a concept; the instance term, over the instance's
      variables and its host*)
    val block_structure =
      (case place of
        Concept_Package.In_Concept name => structure_of thy name
      | Concept_Package.In_Instance name => #1 (Concept_Instance.instance_term_and_concept thy name)
      | Concept_Package.Outside => raise Fail "block_notation");
    val allowed = Term.add_frees block_structure [];
    fun read (raw, mx) =
      let
        val t = Syntax.read_term lthy raw;
        val unexpected = filter_out (member (op =) allowed) (rev (Term.add_frees t []));
        val written_term = XML.content_of (YXML.parse_body raw);
        val _ =
          if null unexpected then ()
          else
            let
              val names = map (quote o #1) unexpected;
              val listed = Concept_Type.commas_and names;
            in
              error ("Unexpected free " ^ Concept_Type.plural names "variable" ^ " " ^
                listed ^ " in the notation of " ^ quote written_term ^
                Position.here (Syntax.read_input_pos raw))
            end;
      in (Assumption.export_term lthy (Local_Theory.target_of lthy) t, mx, written_term) end;
    val args = map read raw_args;
  in
    lthy |> Local_Theory.background_theory (fn thy =>
      let
        fun bind (t, mx, written_term) =
          (case place of
            Concept_Package.In_Concept name =>
              bind_symbol {concept = name, name = written_term, term = t, mixfix = mx}
          | Concept_Package.In_Instance name =>
              bind_instance_symbol {instance = name, instance_term = block_structure,
                name = written_term, term = t, mixfix = mx}
          | Concept_Package.Outside => raise Fail "block_notation")
          #>> Option.map (rpair ("in the notation of " ^ quote written_term));
        val (ignored, thy') = fold_map bind args thy;
        val _ = Option.app warning (declaration_warning_text (map_filter I ignored));
      in thy' end)
  end;



(*the binding of a nested concept instance: its short name is a name of the host concept, the
  instance constant on the host's structure (6.1 "实例名是 key"); none for a global instance*)
fun nested_instance_binding lthy name =
  Concept_Package.block_of lthy |> Option.map (fn host =>
    let val thy = Proof_Context.theory_of lthy in
      {concept = host, key = Long_Name.base_name name,
       term =
        Concept_Type.app thy (Const (name, Logic.unvarifyT_global (Sign.the_const_type thy name)))
          (structure_of thy host)}
    end);

(*where the command has defined the constant, as a definition in the block: rewrites, their
  attributes and the proof read the short name as the new instance (3.7)*)
fun nested_instance_defined name lthy =
  (case nested_instance_binding lthy name of
    SOME {concept, key, term} => concept_defined concept (Binding.name key) NoSyn term lthy
  | NONE => lthy);



(** aliases (6.1 consequence 3) **)

(*what the candidates of the sources here read the bare key as, each applied to its copies as
  reading applies it: those that Isabelle's own reading of the name does not come before (marks
  plan 4.1, level 6 included); variable: whether Isabelle reads the name as a variable*)
fun taken_readings ctxt variable key =
  let
    val thy = Proof_Context.theory_of ctxt;
    val (cands, copies) = candidates ctxt true (type_own ctxt variable key) (sources ctxt) key;
    val (own, of_sources) = List.partition (is_none o #concept) cands;
  in
    of_sources
    |> filter (fn g => not (exists (fn h => precedes thy key h g) own))
    |> map (fn g => Term.betapplys (#term g, copies))
  end;

(*The concept mechanism takes over the parsing of the bare name here (the wording of the alias
  texts): reading takes the name as a trigger, and some source gives it a candidate*)
fun takes_over ctxt key =
  bare_trigger ctxt key andalso not (null (taken_readings ctxt (reads_as_variable ctxt key) key));

(*the constants that an unqualified name key reads as here where it stands for no variable, in
  their order (2.4)*)
fun short_name_consts (ctxt, x) cs =
  if is_name_key (Proof_Context.theory_of ctxt) x andalso not (Long_Name.is_qualified x) then
    let
      val constant =
        Name_Space.declared (Proof_Context.const_space ctxt) (Proof_Context.intern_const ctxt x);
      val consts =
        taken_readings ctxt (not constant) x
        |> map_filter (fn t => (case head_of t of Const (c, _) => SOME c | _ => NONE));
    in cs @ distinct (op =) consts end
  else cs;

(*a constant does not print by a short name whose parsing the concept mechanism takes over
  (6.4 "打印" step 4)*)
fun printable_const (ctxt, x) ok = ok andalso not (takes_over ctxt x);

fun alias_here binding = quote (Binding.name_of binding) ^ Position.here (Binding.pos_of binding);

(*In the block of a concept and in the context of an instance, an alias of a constant gets the
  prefix of the block and reaches the theory.  An alias there of a name whose parsing the concept
  mechanism takes over is refused, as it would take the name under the prefix, that of the
  accessor for a component of the concept itself; so is one whose full name names another
  constant already.  An alias to its own full name is the one that a package gives to what it
  declares, and passes both*)
fun alias_error_text lthy {kind, binding, name} =
  let
    fun refused place reason hint =
      SOME ("The alias " ^ alias_here binding ^ " is not allowed in " ^ place ^ ", because " ^
        reason ^ "\n" ^ hint);
    (*in a block only: a local theory*)
    fun check place =
      let val full = Local_Theory.full_name lthy binding in
        if full = name then NONE
        else if takes_over lthy (Binding.name_of binding) then
          refused place "the concept mechanism takes over the parsing of this short name"
            ("Please write " ^ quote name ^ " instead")
        else if Sign.declared_const (Proof_Context.theory_of lthy) full then
          refused place (quote (Proof_Context.extern_const lthy full) ^ " is already a constant")
            "Please use a different name"
        else NONE
      end;
  in
    if kind <> Markup.constantN then NONE
    else
      (case Concept_Package.place_of lthy of
        Concept_Package.In_Concept _ => check "concept"
      | Concept_Package.In_Instance _ => check "instance contexts"
      | Concept_Package.Outside => NONE)
  end;

(*Elsewhere, where the concept mechanism takes over the name, an alias to what the short name
  already reads changes nothing, as the sources stay in front of it: it has no effect*)
fun alias_warning_text lthy {kind, binding, name} =
  let
    val key = Binding.name_of binding;
    fun reads_target () =
      is_none (Proof_Context.lookup_free lthy key) andalso
      (case try (#1 o Proof_Context.check_const {proper = true, strict = false} lthy) (key, []) of
        SOME (Const (c, _)) => c = name
      | _ => false);
  in
    if kind = Markup.constantN andalso
      Concept_Package.place_of lthy = Concept_Package.Outside andalso
      reads_target () andalso takes_over lthy key
    then
      SOME ("The alias " ^ alias_here binding ^ " has no effect, because the concept mechanism " ^
        "takes over the parsing of the short name " ^ quote key ^
        ", and the short name is overloaded with multiple terms\nPlease write " ^ quote name ^
        " instead")
    else NONE
  end;

(*an alias of a constant: its refusal is an error, otherwise its warning is shown*)
fun alias_check lthy alias =
  (Option.app error (alias_error_text lthy alias);
   Option.app warning (alias_warning_text lthy alias));



(** setup **)

val setup =
  Theory.at_begin tidy
  #> Attrib.setup \<^binding>\<open>notation_precedence\<close> notation_precedence
      "precedence of an overloaded notation"
  #> Context.theory_map
   (Syntax_Phases.Head_Position.add 0
      (fn (ctxt, c) => fn b => b orelse is_template (Proof_Context.theory_of ctxt) c) #>
    Syntax_Phases.Decode_Free.add 0 decode_free #>
    (*priority: concept_reasoner.ML has 0 and concept_import.ML 10 in the same theory*)
    Concept_Package.Header_Symbols.add 0 header_symbols #>
    Concept_Package.Declared.add 5 declared #>
    Concept_Package.Defined.add 0 defined #>
    Concept_Package.Block_Printed.add 0 (fn lthy => fn prts =>
      prts @ map Pretty.str (automatic_lines lthy)) #>
    Proof_Context.New_Marks.add 0 (fn ctxt => fn () => print_automatic_lines ctxt) #>
    Concept_Instance.Defined.add 0 nested_instance_defined #>
    Concept_Instance.Link_Reading.add 0 (fn () => type_fit_reading) #>
    Concept_Instance.Value_Reading.add 0 separate_terms #>
    Concept_Type.Where_Reading.add 0 where_reading #>
    Concept_Package.Header_Reading.add 0 header_reading #>
    Concept_Package.Header_Checked.add 0 header_checked #>
    Concept_Package.Clause_Refused.add 0 clause_refused #>
    Concept_Package.For_Variables.add 0 (fn (ctxt, keyword, vars) => fn () =>
      (refuse_structure_in_for ctxt keyword vars; refuse_index_in_for ctxt vars)) #>
    Local_Theory.Local_Notation.add 0 (fn lthy => fn declare =>
      (case (declare, Concept_Package.place_of lthy) of
        (SOME _, _) => declare
      | (NONE, Concept_Package.Outside) => NONE
      | (NONE, place) => SOME (block_notation place))) #>
    Local_Theory.Local_Alias.add 0 (fn (lthy, alias) => fn () => alias_check lthy alias) #>
    Proof_Context.Implicit_Structure_Type.add 0 (fn (ctxt, T) => fn b =>
      b orelse is_some (concept_of_written_type ctxt T)) #>
    Syntax.New_Mixfix.add 0 (fn (ctxt, decls) => fn () => check_obsolete_usage ctxt decls) #>
    Sign.Syntax_Declarations.add 0 syntax_declarations #>
    Local_Syntax.Const_Declarations.add 0 local_declarations #>
    Proof_Context.Printable_Const.add 0 printable_const #>
    Proof_Context.Short_Name_Consts.add 0 short_name_consts #>
    Syntax_Phases.Term_Check_Stages.add 0 say_unmarked_structures #>
    Syntax_Phases.marks_term_check ~200 "concept_notation" check #>
    Syntax_Phases.term_check' ~1 "concept_placeholder" placeholder_check #>
    Syntax_Phases.term_uncheck 2 "concept_notation" uncheck)
  #> Sign.parse_translation [("_concept_name_index", name_index_tr)]
  #> Sign.print_translation [(Lexicon.mark_const trigger_head, notation_tr')]
  (*the theory of the package starts complete, so that those that import it alone pay nothing*)
  #> complete_theory;

end;
