(*  Title:      concept_type_notation.ML

The short names of types in the blocks of concepts: how a declaration of a type becomes an entry
of the notation table of the type world, how a short name is read, and when a type prints by
one.  A short name is parsed as a stand-in of a type constructor; it is read by the structures
that provide it where it stands: those of the block that the context lies in, which come from
here, and those of the marks in effect.
*)

signature CONCEPT_TYPE_NOTATION =
sig
  type provider =
   {concept: string, structure_type: typ option lazy, type_then: string -> string,
    written: unit -> string, mark: string -> string, pos: Position.T}
  val mark_text: Proof.context -> string -> term -> string
  val structure_of: theory -> string -> term
  val block_structures: Proof.context -> (string * term) list
  val block_providers: Proof.context -> provider list
  val provides_name: Proof.context -> provider list -> string -> provider list
  datatype written_at =
    Structure_Type of string |
    Structure of string |
    Binder of {var: string, used_in: string, used_in_pos: Position.T}
  val late_name_check: Proof.context -> provider list -> provider list -> (unit -> written_at) ->
    typ -> unit
  val bound_in_theories: string -> string list -> string
  val read: Proof.context -> provider list -> Position.report list * typ ->
    Position.report list * typ
  val without_stand_ins: Proof.context -> (typ -> Position.report list * typ) -> typ -> typ
  type alias_kind =
   {markup: string, noun: string, overloaded_with: string, taken: string -> bool,
    no_effect: string * string -> bool, declared: string -> bool, extern: string -> string}
  val alias_error_text: local_theory -> alias_kind ->
    {kind: string, binding: binding, name: string} -> string option
  val alias_warning_text: local_theory -> alias_kind ->
    {kind: string, binding: binding, name: string} -> string option
  val alias_check: local_theory -> alias_kind -> {kind: string, binding: binding, name: string} ->
    unit
  val type_alias_kind: local_theory -> (unit -> provider list) -> alias_kind
  val printable: Proof.context -> (unit -> provider list) -> string -> bool
  val short_name: Proof.context -> (unit -> provider list) -> string -> string option
end;

structure Concept_Type_Notation: CONCEPT_TYPE_NOTATION =
struct

structure Table = Concept_Type_Notation_Table;


(** declaring **)

(*the type constructor that a meaning is, applied to the parameters: the meaning of the short
  name of a type that the theory has*)
fun global_type params (Type (name, Ts)) =
      if Ts = map (fn a => TFree (a, [])) params then SOME name else NONE
  | global_type _ _ = NONE;

(*the type variables of a meaning that are not the parameters, in the order of appearance*)
fun fixed_of params rhs =
  rev (Term.add_tfree_namesT rhs []) |> filter_out (member (op =) params);

fun type_variables noun vs =
  Concept_Type.plural vs noun ^ " " ^ Concept_Type.commas_and (map quote vs);

(*the type of Isabelle that a context reads a name as; a hidden name where it has none*)
fun type_name ctxt = Name_Space.intern (Proof_Context.type_space ctxt);

(*what each level of the block of a concept read the name of a short name as when the block
  declared the short name*)
structure Declared_Here = Proof_Data
(
  type T = string Symtab.table;
  fun init _ = Symtab.empty;
);

(*A short name of the block of a concept.  A concealed type is internal to the package that
  declared it and gets none*)
fun register concept (b, params, mx, rhs) lthy =
  let
    val _ = Mixfix.is_empty mx orelse
      error ("It is not supported yet to bind a mixfix annotation to the type " ^
        quote (Binding.name_of b) ^ Position.here (Binding.pos_of b) ^ ", which depends on the " ^
        type_variables "type parameter" (fixed_of params rhs) ^ " of concept " ^
        quote (Long_Name.base_name concept) ^ "\nPlease remove the mixfix annotation");
    val global = global_type params rhs;
    (*a declaration that gives the theory a type registers that type, by the name declared; a
      type abbreviation that Typedecl.abbrev offers to this package gives it none
      (Typedecl.Local_Type_Names)*)
    val abbreviation =
      (case rhs of Type (name, _) => name <> Local_Theory.full_name lthy b | _ => true);
  in
    if exists (Name_Space.is_concealed (Proof_Context.type_space lthy)) (the_list global)
    then lthy
    else
      lthy
      |> Local_Theory.background_theory_result
        (Table.register_type_key
          {concept = concept, key = b, params = params, rhs = rhs, abbreviation = abbreviation})
      |-> (fn {concept, key, pos, id = (_, serial), ...} => fn lthy' =>
        (if is_none global then
          Context_Position.report lthy' pos
            (Position.make_entity_markup {def = true} serial Markup.type_nameN
              (Long_Name.append concept key, pos))
         else ();
         lthy' |> Local_Theory.map_contexts (K (fn ctxt =>
           Declared_Here.map (Symtab.update (key, type_name ctxt key)) ctxt))))
  end;

val _ =
  Theory.setup (Context.theory_map (Typedecl.Local_Type_Names.add 0 (fn (lthy, fixed) =>
    fn NONE =>
        (case Concept_Package.place_of lthy of
          Concept_Package.In_Concept concept =>
            let val {args, ...} = Concept_Type.the_info (Proof_Context.theory_of lthy) concept
            in if subset (op =) (fixed, map #1 args) then SOME (register concept) else NONE end
        | Concept_Package.In_Instance _ =>
            if null fixed then NONE
            else
              SOME (fn (b, params, _, rhs) => fn _ =>
                error ("It is not supported yet to declare the type " ^
                  quote (Binding.name_of b) ^ Position.here (Binding.pos_of b) ^
                  ", which depends on the " ^ type_variables "type variable" (fixed_of params rhs) ^
                  ", in the context of a concept instance"))
        | Concept_Package.Outside => NONE)
      | some => some)));


(** reading **)

(*A structure that provides short names where a type is read: the concept by which it is read;
  its type, checked, none where it is not known yet, found only where a meaning needs it; the
  type of Isabelle that a name was read as when the structure took effect; how the structure is
  written; how a mark of a given concept on it is written (mark_text); the position of its mark,
  none for the structure of a block*)
type provider =
 {concept: string, structure_type: typ option lazy, type_then: string -> string,
  written: unit -> string, mark: string -> string, pos: Position.T};

(*a mark of the concept c on the structure K as messages quote it: the term C K on one line*)
fun mark_text ctxt c K =
  Pretty.unformatted_string_of (Syntax.pretty_term ctxt (Const (c, dummyT) $ K));

(*the structure that the entries of a concept speak of*)
fun structure_of thy name = Free ("\<S>", #scheme (Concept_Type.the_info thy name));

(*The structures of the block that the context lies in, each with its concept, for both tables
  of notations: the structure of the block of a concept; in the context of an instance the
  instance term and, for an instance in a concept whose instance term has its structure, that
  structure*)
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

(*The structures of a block provide the short names of their concepts.  A block starts from the
  names of the theory and replays no alias, and its declarations get into the theory under its
  mandatory path only: the theory reads a name as the block did when it was opened.  For a
  short name that the block of a concept has declared, the structure counts from that
  declaration*)
fun block_providers ctxt : provider list =
  let
    val theory_type = Name_Space.intern (Sign.type_space (Proof_Context.theory_of ctxt));
    val declared = Declared_Here.get ctxt;
    fun type_then key = the_default (theory_type key) (Symtab.lookup declared key);
  in
    block_structures ctxt |> map (fn (concept, t) =>
      {concept = concept, structure_type = Lazy.value (SOME (fastype_of t)),
       type_then = type_then, written = fn () => Syntax.string_of_term ctxt t,
       mark = fn c => mark_text ctxt c t, pos = Position.none})
  end;

(*the reports of a short name that is read by an entry: those of the type constructor that
  it stands for, or a reference to the entry*)
fun entry_reports ctxt pos (e: Table.entry) =
  if Context_Position.is_reported ctxt pos then
    map (pair pos)
      ((case Table.type_constructor e of
        SOME name => Name_Space.markups (Proof_Context.type_space ctxt) name
      | NONE =>
          [Position.make_entity_markup {def = false} (#2 (#id e)) Markup.type_nameN
            (Long_Name.append (#concept e) (#key e), #pos e)]) @ [Markup.tconst])
  else [];

(*A short name that no structure provides is a type name of the context, read as any other;
  where the context has no such type, the text of that error is followed by what the name is*)
fun not_provided ctxt (key, _: Position.T) (reports, T) =
  Syntax_Phases.check_stand_ins ctxt (reports, T)
    handle ERROR msg =>
      (case
        sort_strings (map Long_Name.base_name (Table.declaring (Proof_Context.theory_of ctxt) key))
       of
        [] => error msg
      | concepts =>
          let
            val named =
              if length concepts <= 3 then Concept_Type.commas_and (map quote concepts)
              else
                commas (map quote (take 3 concepts)) ^ " and " ^
                  string_of_int (length concepts - 3) ^ " more";
          in
            error (cat_lines
             [msg,
              "It is a type name of " ^ Concept_Type.plural concepts "concept" ^ " " ^ named ^
                ", but no structure here provides it",
              "Please write the intended type directly instead of the name"])
          end);

fun bad_arguments (key, pos) arguments ({params, ...}: Table.entry) =
  error ("Bad number of arguments for the type " ^ quote key ^ Position.here pos ^ ": " ^
    string_of_int (length arguments) ^ " given, " ^ string_of_int (length params) ^ " expected");

(*the end of the first line of an ambiguity where a concept binds the key in two or more
  theories (12.2, 12.8), the theories in the order of the candidate lines*)
fun bound_in_theories concept theories =
  ": concept " ^ quote (Long_Name.base_name concept) ^ " binds it in " ^
  (case theories of
    [th1, th2] => "both " ^ quote th1 ^ " and " ^ quote th2
  | _ => Concept_Type.commas_and (map quote theories));

(*the approved texts for a short name that the structures of a context read as different types.
  Where they all read it through one concept, and the candidates come from entries of one
  concept in two or more theories, the first line names that concept and those theories, and
  the candidates come alone (as concept_notation.ML does for terms).  Otherwise each candidate
  comes with the concept of its provider, or with the concept that declares its entry where one
  provider has several.  A candidate comes with the index of its provider*)
fun ambiguous ctxt (key, pos) arguments (candidates: ((int * provider) * Table.entry) list) =
  let
    val types = candidates |> map (fn (_, e) => Table.string_of_meaning ctxt e arguments);
    (*entries of one declaring concept from several theories: they all count only after a
      merge*)
    val bound_in =
      (case distinct (op =) (map (fn ((_, p: provider), _) => #concept p) candidates) of
        [_] =>
          map #2 candidates
          |> partition_eq (op = o apply2 #concept)
          |> get_first (fn entries =>
              (case distinct (op =) (map (Long_Name.base_name o #1 o #id) entries) of
                theories as _ :: _ :: _ => SOME (#concept (hd entries), theories)
              | _ => NONE))
      | _ => NONE);
    fun width s = Symbol.length (Symbol.explode (Protocol_Message.clean_output s));
    val column = fold (Integer.max o width) types 0 + 4;
    fun from ((i, p), e: Table.entry) =
      let
        val concept =
          if length (filter (fn ((j, _), _) => i = j) candidates) > 1
          then #concept e else #concept p;
      in quote (#mark p concept) ^ Position.here (#pos p) end;
    val (cause, rows) =
      (case bound_in of
        SOME (d, theories) => (bound_in_theories d theories, map (prefix "  ") types)
      | NONE =>
          ("", map2 (fn s => fn candidate =>
              "  " ^ s ^ Symbol.spaces (column - width s) ^ "(from " ^ from candidate ^ ")")
            types candidates));
  in
    error (cat_lines
      (("Ambiguous type name " ^ quote key ^ Position.here pos ^ cause) :: "Candidates:" :: rows @
       ["Please write one of the above candidate types"]))
  end;

(*the approved texts for a short name whose meaning depends on the type of a structure that is
  not known yet: one for a type abbreviation, one for a type of the theory, which hides
  parameters, printed by its name here (12.8)*)
fun unknown_type ctxt (key, pos) ({written, pos = mark_pos, ...}: provider) (e: Table.entry) =
  let
    val (what, instead) =
      (case (#abbreviation e, #rhs e) of
        (false, Type (name, Ts)) =>
          ("The type ",
           "write " ^ quote (Proof_Context.extern_type ctxt name) ^ " with its " ^
            Concept_Type.plural Ts "type argument" ^ " instead")
      | _ => ("The type abbreviation ", "write the unfolded type instead of the abbreviation"));
  in
    error (what ^ quote key ^ Position.here pos ^
      " depends on the type of the structure " ^ quote (written ()) ^ Position.here mark_pos ^
      ", which is not known yet\nPlease declare the type of " ^ quote (written ()) ^
      " before this place, or " ^ instead)
  end;

(*whether an expanded entry depends on the type of the structure: the type parameters of the
  concept are its only fixed type variables*)
fun depends_on_structure ({rhs, ...}: Table.entry) = Term.exists_subtype is_TFree rhs;

(*whether a structure provides a key where the context reads the name as c.  It does not
  provide the name of a type that was declared after it took effect: there the context reads
  the name as another type than it did then*)
fun provides thy c key ({concept, type_then, ...}: provider) =
  (Long_Name.is_hidden c orelse c = type_then key) andalso
  not (null (Table.lookup thy concept key));

(*the providers that provide the short name here*)
fun provides_name ctxt providers key =
  filter (provides (Proof_Context.theory_of ctxt) (type_name ctxt key) key) providers;

(*where a type that R2 of concept D is about is written: as the type of the structure given, inside
  that structure, or as the type of the bound variable var, which the structure used_in uses*)
datatype written_at =
  Structure_Type of string |
  Structure of string |
  Binder of {var: string, used_in: string, used_in_pos: Position.T};

(*R2 of concept D: an error where a short name of a type in T, read before the structures written
  after its place, is provided by none of providers, those before the place, but by one of later,
  those written after it whose scopes hold the place.  written_at: found only for the error*)
fun late_name_check ctxt providers later written_at T =
  let
    fun late (name as (key, _)) =
      if not (null (provides_name ctxt providers key)) then NONE
      else (case provides_name ctxt later key of [] => NONE | ls => SOME (name, ls));
    fun stand_in (Type (a, _)) = (case Term_Position.dest_stand_in a of SOME n => cons n | NONE => I)
      | stand_in _ = I;
    val names = rev (fold_subtypes stand_in T []);
  in
    (case get_first late names of
      NONE => ()
    | SOME ((key, pos), ls) =>
        let
          (*the place of T; why T is read before the later structures, where the place does not
            say it; the name that they are written after*)
          val (place, cause, name) =
            (case written_at () of
              Structure_Type K => ("in the type of the structure " ^ quote K, "", K)
            | Structure K => ("in the structure " ^ quote K, "", K)
            | Binder {var, used_in, used_in_pos} =>
                ("in the type of " ^ quote var,
                 "the structure " ^ quote used_in ^ Position.here used_in_pos ^ " uses " ^
                  quote var ^ ", and ", var));
          (*a structure with several marks once*)
          val structures =
            distinct (eq_fst (op =)) (map (fn {written, pos, ...} => (quote (written ()), pos)) ls);
          val (provide, it) =
            (case structures of [(K, _)] => ("provides", K) | _ => ("provide", "one of them"));
          val stock = type_name ctxt key;
        in
          error ("The type name " ^ quote key ^ Position.here pos ^ " " ^ place ^
            " cannot be read yet: " ^ cause ^ "only the " ^
            Concept_Type.plural structures "structure" ^ " " ^
            Concept_Type.commas_and (map (fn (K, pos) => K ^ Position.here pos) structures) ^
            ", written after " ^ quote name ^ ", " ^ provide ^ " it\n" ^
            "Please write " ^ it ^ " before " ^ quote name ^
            ", or write the intended type directly instead of the name" ^
            (if Long_Name.is_hidden stock then ""
             else "; or please write " ^ quote stock ^ " if that type is meant"))
        end)
  end;

(*the types of the type parameters of a concept at a structure of the type T, where they are
  not those parameters themselves*)
fun parameters thy concept T = Concept_Type.parameters_at thy concept T |> filter_out (op =);

(*how the structures that provide a key read it: by the entries of their providers, each with the
  index of its provider; or not, by the first entry, in the order of the providers, whose meaning
  needs the type of a structure that is not known yet, with its provider*)
datatype provided =
  Entries of ((int * provider) * Table.entry) list |
  Unknown_Type of provider * Table.entry;

(*How the structures that provide a key here read it, without errors: reading raises its errors
  from it, printing judges by it.  The type of the structure is found only for an entry whose
  right-hand side as declared, not expanded, has a type parameter of the concept: on any other
  Table.at changes nothing.  A structure whose type is no instance of its concept's provides no
  name whose meaning needs its type, as on the term side*)
fun provided_entries ctxt providers key =
  let
    val thy = Proof_Context.theory_of ctxt;
    exception UNKNOWN_TYPE of provider * Table.entry;
    fun entries (i, p as {concept, structure_type, ...}: provider) =
      let
        fun at (e: Table.entry) =
          if not (depends_on_structure e) then e
          else
            (case Lazy.force structure_type of
              SOME U => Table.at (parameters thy concept U) e
            | NONE =>
                if depends_on_structure (Table.expanded thy e) then raise UNKNOWN_TYPE (p, e)
                else e);
      in map (pair (i, p) o at) (Table.lookup thy concept key) end
      handle Type.TYPE_MATCH => [];
  in
    Entries
      (map_index I providers
        |> filter (provides thy (type_name ctxt key) key o #2)
        |> maps entries)
    handle UNKNOWN_TYPE (p, e) => Unknown_Type (p, e)
  end;

(*A type without the stand-ins of short names: each is read by the structures that provide its
  name, which must all read it as the same type; one that no structure provides is a type name
  of the context.  A structure whose type is not known yet reads only the meanings that do not
  depend on it*)
fun read ctxt (providers: provider list) (reports, T) =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun typ (Type (a, Ts)) reports =
          let val (Ts', reports') = fold_map typ Ts reports in
            (case Term_Position.dest_stand_in a of
              NONE => (Type (a, Ts'), reports')
            | SOME (name as (key, pos)) =>
                (case provided_entries ctxt providers key of
                  Unknown_Type (p, e) => unknown_type ctxt name p e
                | Entries [] => swap (not_provided ctxt name (reports', Type (a, Ts')))
                | Entries (all as (_, e) :: _) =>
                    let
                      val _ = all |> List.app (fn (_, e') =>
                        if length (#params e') = length Ts' then ()
                        else bad_arguments name Ts' e');
                      val _ =
                        (case distinct (Table.same_meaning thy o apply2 #2) all of
                          [_] => ()
                        | different => ambiguous ctxt name Ts' different);
                    in (Table.instance e Ts', entry_reports ctxt pos e @ reports') end))
          end
      | typ T reports = (T, reports);
  in swap (typ T reports) end;

(*a type without its stand-ins, read by read, whose reports are made*)
fun without_stand_ins ctxt read T =
  if Term_Position.has_stand_in T then
    let val (reports, T') = read T
    in Context_Position.reports ctxt reports; T' end
  else T;

(*The checks of an alias of a name of one kind (markup), for both tables of notations: noun, what
  a name already declared is; overloaded_with, what a short name is overloaded with; taken, of a
  short name, whether the concept mechanism takes over its parsing here; no_effect, of a short
  name and the name the alias is to, whether it still does so after the alias*)
type alias_kind =
 {markup: string, noun: string, overloaded_with: string, taken: string -> bool,
  no_effect: string * string -> bool, declared: string -> bool, extern: string -> string};

fun alias_here binding = quote (Binding.name_of binding) ^ Position.here (Binding.pos_of binding);

(*In the block of a concept and in the context of an instance, an alias gets the prefix of the
  block and reaches the theory.  An alias there of a name whose parsing the concept mechanism
  takes over is refused, and so is one whose full name names another one already; an alias to
  its own full name is the one that a package gives to what it declares, and passes both*)
fun alias_error_text lthy ({markup, noun, taken, declared, extern, ...}: alias_kind)
    {kind, binding, name} =
  let
    fun refused place reason hint =
      SOME ("The alias " ^ alias_here binding ^ " is not allowed in " ^ place ^ ", because " ^
        reason ^ "\n" ^ hint);
    (*in a block only: a local theory*)
    fun check place =
      let val full = Local_Theory.full_name lthy binding in
        if full = name then NONE
        else if taken (Binding.name_of binding) then
          refused place "the concept mechanism takes over the parsing of this short name"
            ("Please write " ^ quote name ^ " instead")
        else if declared full then
          refused place (quote (extern full) ^ " is already a " ^ noun) "Please use a different name"
        else NONE
      end;
  in
    if kind <> markup then NONE
    else
      (case Concept_Package.place_of lthy of
        Concept_Package.In_Concept _ => check "concept"
      | Concept_Package.In_Instance _ => check "instance contexts"
      | Concept_Package.Outside => NONE)
  end;

(*Elsewhere, an alias after which the concept mechanism still takes over the name has no effect*)
fun alias_warning_text lthy ({markup, overloaded_with, no_effect, ...}: alias_kind)
    {kind, binding, name} =
  let val key = Binding.name_of binding in
    if kind = markup andalso Concept_Package.place_of lthy = Concept_Package.Outside andalso
      no_effect (key, name)
    then
      SOME ("The alias " ^ alias_here binding ^ " has no effect, because the concept mechanism " ^
        "takes over the parsing of the short name " ^ quote key ^
        ", and the short name is overloaded with multiple " ^ overloaded_with ^
        "\nPlease write " ^ quote name ^ " instead")
    else NONE
  end;

(*an alias of one kind: its refusal is an error, otherwise its warning is shown*)
fun alias_check lthy alias_kind alias =
  (Option.app error (alias_error_text lthy alias_kind alias);
   Option.app warning (alias_warning_text lthy alias_kind alias));

(*An alias of a type: the concept mechanism takes over a short name that a structure provides.
  The structures are found only for a short name*)
fun type_alias_kind lthy providers : alias_kind =
  let
    val thy = Proof_Context.theory_of lthy;
    fun provided key c = Table.is_key thy key andalso exists (provides thy c key) (providers ());
  in
    {markup = Markup.type_nameN, noun = "type", overloaded_with = "types",
     taken = fn key => provided key (type_name lthy key),
     no_effect = fn (key, name) => provided key name,
     declared = Sign.declared_tyname thy,
     extern = fn full => Proof_Context.extern_type (Proof_Context.init_global thy) full}
  end;

(*Whether a type may print by the name x where the structures are those that providers give:
  not by a short name that one of them provides, which reads back as what it provides.  They
  are found only for a short name*)
fun printable ctxt providers x =
  not (Table.is_key (Proof_Context.theory_of ctxt) x) orelse
  null (provides_name ctxt (providers ()) x);

(*The short name by which the type constructor c prints in a type where the structures are those
  that providers give: its base name x, where x is a key and no keyword here, and the structures
  that provide x read it by one meaning, without the type of a structure that is not known yet,
  and that meaning is c applied to the parameters of the entries (10.7).  The structures are
  found only for a key*)
fun short_name ctxt providers c =
  let
    val thy = Proof_Context.theory_of ctxt;
    val x = Long_Name.base_name c;
    (*the meaning of an entry is c applied to its parameters, also where the entry names an
      abbreviation of the theory that expands to it, which Table.type_constructor would miss; not
      where c has another number of arguments, as a type with hidden parameters has*)
    fun means_c (e as {params, ...}: Table.entry) =
      try (Sign.certify_typ thy) (Type (c, map_index (Table.param o #1) params)) =
        SOME (#rhs (Table.expanded thy e));
  in
    if not (Table.is_key thy x) orelse Syntax.is_keyword (Proof_Context.syntax_of ctxt) x then NONE
    else
      (case provided_entries ctxt (providers ()) x of
        Entries (all as (_, e) :: _) =>
          if forall (fn (_, e') => Table.same_meaning thy (e, e')) all andalso means_c e
          then SOME x else NONE
      | _ => NONE)
  end;

(*A name that some concept has declared is parsed as a stand-in.  A type that is read on its own
  loses its stand-ins as it is parsed; one that reaches the check of types otherwise loses them in
  the same way, at stage -201.  Concept D reads them in terms and registers the hooks that find
  the structures*)
val _ =
  Theory.setup (Context.theory_map
   (Syntax_Phases.Stand_In_Name.add 0 (fn (ctxt, name) => fn known =>
      known orelse Table.is_key (Proof_Context.theory_of ctxt) name) #>
    Syntax_Phases.typ_check' ~201 "concept_type_notation" (fn Ts => fn ctxt =>
      if exists Term_Position.has_stand_in Ts
      then SOME (map (without_stand_ins ctxt (Syntax_Phases.read_stand_ins ctxt)) Ts, ctxt)
      else NONE)));

end;
