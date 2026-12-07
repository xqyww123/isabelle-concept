(*  Title:      concept_type_notation.ML

The short names of types in the blocks of concepts: how a declaration of a type becomes an entry
of the notation table of the type world, and how a short name is read.  A short name is parsed
as a stand-in of a type constructor; it is read by the structures that provide it where it
stands, which here are only the structures of a block: of a concept, or of an instance.
*)

signature CONCEPT_TYPE_NOTATION =
sig
  type marker =
   {concept: string, inst: (typ * typ) list, type_then: string -> string,
    written: unit -> string, pos: Position.T}
  val markers: Proof.context -> marker list
  val read: Proof.context -> marker list -> Position.report list * typ ->
    Position.report list * typ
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
  in
    if exists (Name_Space.is_concealed (Proof_Context.type_space lthy)) (the_list global)
    then lthy
    else
      lthy
      |> Local_Theory.background_theory_result
        (Table.register_type_key {concept = concept, key = b, params = params, rhs = rhs})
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

(*A structure that provides short names where a type is read: the concept by which it is read,
  the types of the type parameters of that concept, the type of Isabelle that a name was read
  as when the structure took effect, and how the structure is written, with the position of its
  mark; none for the structure of a block*)
type marker =
 {concept: string, inst: (typ * typ) list, type_then: string -> string,
  written: unit -> string, pos: Position.T};

(*The structures of a block provide the short names of their concepts: the structure of the
  block of a concept; in the context of an instance the instance term and, for an instance in
  a concept, the structure of that concept.  A block starts from the names of the theory and
  replays no alias, and its declarations get into the theory under its mandatory path only: the
  theory reads a name as the block did when it was opened.  For a short name that the block of
  a concept has declared, the structure counts from that declaration*)
fun markers ctxt =
  let
    val thy = Proof_Context.theory_of ctxt;
    val theory_type = Name_Space.intern (Sign.type_space thy);
    fun marker concept inst type_then written : marker =
      {concept = concept, inst = inst, type_then = type_then, written = written,
       pos = Position.none};
    fun at_type concept T = marker concept (Table.parameters_at thy concept T) theory_type;
  in
    (case Concept_Package.place_of ctxt of
      Concept_Package.In_Concept concept =>
        let
          val declared = Declared_Here.get ctxt;
          fun type_then key = the_default (theory_type key) (Symtab.lookup declared key);
        in [marker concept [] type_then (K "\<S>")] end
    | Concept_Package.In_Instance x =>
        let
          val {term, rule, ...} = Concept_Instance.instance_elements thy x;
          val concept = dest_Const_name (Term.head_of (HOLogic.dest_Trueprop (Thm.concl_of rule)));
        in
          at_type concept (fastype_of term) (fn () => Syntax.string_of_term ctxt term) ::
          (the_list (Concept_Instance.host_concept thy x) |> map (fn host =>
            at_type host (Proof_Context.infer_type ctxt ("\<S>", dummyT)) (K "\<S>")))
        end
    | Concept_Package.Outside => [])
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

(*the approved text for a short name that the structures of a context read as different types;
  each candidate with the concept of its structure, or with the concept that declares its
  entry where one structure has several.  A candidate comes with the index of its structure*)
fun ambiguous ctxt (key, pos) arguments (candidates: ((int * marker) * Table.entry) list) =
  let
    val types = candidates |> map (fn (_, e) => Table.string_of_meaning ctxt e arguments);
    fun width s = Symbol.length (Symbol.explode (Protocol_Message.clean_output s));
    val column = fold (Integer.max o width) types 0 + 4;
    fun from ((i, m), e: Table.entry) =
      let
        val concept =
          if length (filter (fn ((j, _), _) => i = j) candidates) > 1
          then #concept e else #concept m;
      in quote (Long_Name.base_name concept ^ " " ^ #written m ()) ^ Position.here (#pos m) end;
  in
    error (cat_lines
      (("Ambiguous type name " ^ quote key ^ Position.here pos) ::
       "Candidates:" ::
       map2 (fn s => fn candidate =>
          "  " ^ s ^ Symbol.spaces (column - width s) ^ "(from " ^ from candidate ^ ")")
         types candidates @
       ["Please write one of the above candidate types"]))
  end;

(*the entries that the markers read a key by where the context reads the name as c, each with
  the index of its marker.  A marker does not provide the name of a type that was declared after
  it took effect: there the context reads the name as another type than it did then*)
fun candidates ctxt (markers: marker list) c key =
  let val thy = Proof_Context.theory_of ctxt in
    flat (markers |> map_index (fn (i, m) =>
      if not (Long_Name.is_hidden c) andalso c <> #type_then m key then []
      else map (pair (i, m) o Table.at (#inst m)) (Table.lookup thy (#concept m) key)))
  end;

(*A type without the stand-ins of short names: each is read by the markers that provide its
  name, which must all read it as the same type; one that no marker provides is a type name of
  the context*)
fun read ctxt (markers: marker list) (reports, T) =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun typ (Type (a, Ts)) reports =
          let val (Ts', reports') = fold_map typ Ts reports in
            (case Term_Position.dest_stand_in a of
              NONE => (Type (a, Ts'), reports')
            | SOME (name as (key, pos)) =>
                (case candidates ctxt markers (type_name ctxt key) key of
                  [] => swap (not_provided ctxt name (reports', Type (a, Ts')))
                | all as (_, e) :: _ =>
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

(*the types of one check without their stand-ins; the markers of the context are found once*)
fun read_typs ctxt =
  let val ms = markers ctxt in
    fn T =>
      if Term_Position.has_stand_in T then
        let val (reports, T') = read ctxt ms ([], T)
        in Context_Position.reports ctxt reports; T' end
      else T
  end;

(*In the block of a concept and in the context of an instance, an alias gets the prefix of the
  block and reaches the theory.  An alias there of a name that a structure provides is refused,
  and so is one whose full name is that of a type already; an alias to its own full name is the
  one that a package gives to the type it declares, and takes no name*)
fun alias_error lthy {kind, binding, name} =
  let
    val thy = Proof_Context.theory_of lthy;
    val key = Binding.name_of binding;
    val full = Local_Theory.full_name lthy binding;
    fun refused place reason hint =
      error ("The alias " ^ quote key ^ Position.here (Binding.pos_of binding) ^
        " is not allowed in " ^ place ^ ", because " ^ reason ^ "\n" ^ hint);
    fun check place =
      if Table.is_key thy key andalso
        not (null (candidates lthy (markers lthy) (type_name lthy key) key))
      then
        refused place "the concept mechanism takes over the parsing of this short name"
          ("Please write " ^ quote name ^ " instead")
      else if Sign.declared_tyname thy full then
        refused place
          (quote (Proof_Context.extern_type (Proof_Context.init_global thy) full) ^
            " is already a type")
          "Please use a different name"
      else ();
  in
    if kind <> Markup.type_nameN orelse full = name then ()
    else
      (case Concept_Package.place_of lthy of
        Concept_Package.In_Concept _ => check "concept"
      | Concept_Package.In_Instance _ => check "instance contexts"
      | Concept_Package.Outside => ())
  end;

(*A name that some concept has declared is parsed as a stand-in.  A type that is read on its own
  loses its stand-ins as it is parsed; one that reaches the check of types otherwise, or stands
  in a term, loses them at stage -201, before concept D's pass at -200 and every other check*)
val _ =
  Theory.setup (Context.theory_map
   (Syntax_Phases.Stand_In_Name.add 0 (fn (ctxt, name) => fn known =>
      known orelse Table.is_key (Proof_Context.theory_of ctxt) name) #>
    Syntax_Phases.Read_Stand_Ins.add 0 (fn ctxt => read ctxt (markers ctxt)) #>
    (*the term side has priority 0 in the same theory*)
    Local_Theory.Local_Alias.add 1 (fn (lthy, alias) => fn () => alias_error lthy alias) #>
    Syntax_Phases.typ_check' ~201 "concept_type_notation" (fn Ts => fn ctxt =>
      if exists Term_Position.has_stand_in Ts then SOME (map (read_typs ctxt) Ts, ctxt)
      else NONE) #>
    Syntax_Phases.term_check' ~201 "concept_type_notation" (fn ts => fn ctxt =>
      if Table.no_keys (Proof_Context.theory_of ctxt) orelse
        not (exists (Term.exists_type Term_Position.has_stand_in) ts)
      then NONE
      else SOME (map (Term.map_types (read_typs ctxt)) ts, ctxt))));

end;
