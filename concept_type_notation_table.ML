(*  Title:      concept_type_notation_table.ML

The notation table of the type world: the short names of the types that the blocks of concepts
declare.  A block declares a short name as a type over the type parameters of its concept and
the parameters that the user writes; the theory gets no type for it.  The table of a concept
holds its own short names and those of its sources: its major parent, and the assumptions of
its header on its structure, itself or under views of major parents.  The data of a theory keep
what each concept declares; the table of a concept is computed from them where it is read, so
a short name that the block of an ancestor declares later reaches every descendant.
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

fun merge (Versions vs1, Versions vs2) = Versions (AList.merge (op =) (K true) (vs1, vs2));

end;

end;


signature CONCEPT_TYPE_NOTATION_TABLE =
sig
  type source = {concept: string, views: string list, inst: (typ * typ) list, level: bool}
  type part =
   {args: (string * sort) list, scheme: typ, owner: string, above: string option,
    sources: source list}
  val get_part: theory -> string -> part option
  val parameters_at: theory -> string -> typ -> (typ * typ) list
  val part_with: theory -> string -> (string * string list) list -> part
  val part_of: theory -> string -> part
  type entry =
   {concept: string, key: string, params: string list, rhs: typ, abbreviation: bool,
    pos: Position.T, id: Superseding.id}
  val param: int -> typ
  val type_constructor: entry -> string option
  val at: (typ * typ) list -> entry -> entry
  val instance: entry -> typ list -> typ
  val expanded: theory -> entry -> entry
  val same_meaning: theory -> entry * entry -> bool
  val string_of_meaning: Proof.context -> entry -> typ list -> string
  val register_type_key:
    {concept: string, key: binding, params: string list, rhs: typ, abbreviation: bool} ->
    theory -> entry * theory
  val no_keys: theory -> bool
  val is_key: theory -> string -> bool
  val declaring: theory -> string -> string list
  val lookup: theory -> string -> string -> entry list
end;

structure Concept_Type_Notation_Table: CONCEPT_TYPE_NOTATION_TABLE =
struct

(** what a concept gives to its tables, as it is declared **)

(*A source of a concept: a parent edge (Concept_Package.parent_edges), the concept that holds of
  the structure under views of major parents, by their constants, the one applied first at the
  head; none for the structure itself.  inst: the types of the type parameters of the source;
  level: its structure has the type of the structure of the major parent*)
type source = {concept: string, views: string list, inst: (typ * typ) list, level: bool};

(*args, scheme: the type parameters and the type of the structure; owner: the concept owning
  that type; above: the concept owning the type of the structure of the major parent.  Stored
  as a concept is declared: this file is loaded before any concept is*)
type part =
 {args: (string * sort) list, scheme: typ, owner: string, above: string option,
  sources: source list};

structure Parts = Theory_Data
(
  type T = part Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.merge (K true);
);

val get_part = Symtab.lookup o Parts.get;

(*the types of the type parameters of concept D at a structure of the type T*)
fun parameters_at thy D T =
  let
    val {args, scheme, ...} = Concept_Type.the_info thy D;
    val tyenv = Sign.typ_match thy (Logic.varifyT_global scheme, T) Vartab.empty;
  in
    args |> map (fn (a, sort) => (TFree (a, sort), Envir.subst_type tyenv (TVar ((a, 0), sort))))
  end;

(*the part of a concept with the given parent edges, as Concept_Package.parent_edges has them:
  also before the concept is stored*)
fun part_with thy name edges : part =
  let
    val {args, parent, owner, scheme, ...} = Concept_Type.the_info thy name;
    val S = Free ("\<S>", scheme);
    val major_type = Option.map (Concept_Type.value_type thy) parent;
    fun source (D, views) =
      let val T = fastype_of (Concept_Type.apply_views thy views S) in
        {concept = D, views = views, inst = parameters_at thy D T,
         level = (major_type = SOME T)}
      end;
  in
    {args = args, scheme = scheme, owner = owner,
     above = Option.map (fn (_, P) => #owner (Concept_Type.the_info thy P)) parent,
     sources = map source edges}
  end;

fun part_of thy name = part_with thy name (Concept_Package.parent_edges thy name);

(*priority: concept_reasoner.ML has 0 and concept_import.ML 10 in the same theory*)
val _ =
  Theory.setup (Context.theory_map (Concept_Package.Declared.add 20 (fn name => fn thy =>
    Parts.map (Symtab.update (name, part_of thy name)) thy)));


(** entries **)

(*A short name of the concept that declares it, the key.  params: the user's own parameters, as
  written; rhs: the type that the key stands for, in which the user's parameters are the
  schematic type variables param 0, param 1, ... and the type parameters of a concept are fixed
  type variables with the sorts of its declaration: those of the declaring concept as the entry
  is stored, those of the concept whose table is read as lookup hands it out; abbreviation: the
  short name comes from a type abbreviation, which gives the theory no type, not from a type of
  the theory (10.2)*)
type entry =
 {concept: string, key: string, params: string list, rhs: typ, abbreviation: bool,
  pos: Position.T, id: Superseding.id};

(*no type variable that a user writes has this name*)
fun param i = TVar (("'", i), []);

fun map_rhs f ({concept, key, params, rhs, abbreviation, pos, id}: entry) : entry =
  {concept = concept, key = key, params = params, rhs = f rhs, abbreviation = abbreviation,
   pos = pos, id = id};

(*the type constructor that an entry stands for, applied to its parameters: the short name of a
  type that the theory has*)
fun type_constructor ({params, rhs = Type (name, Ts), ...}: entry) =
      if Ts = map_index (param o #1) params then SOME name else NONE
  | type_constructor _ = NONE;

(*an entry at types of the type parameters of its concept*)
fun at [] e = e
  | at inst e = map_rhs (Term.typ_subst_atomic inst) e;

(*the type that an entry stands for at arguments, as many as it has parameters*)
fun instance ({params, rhs, ...}: entry) arguments =
  Term.typ_subst_atomic (map_index (fn (i, _) => (param i, nth arguments i)) params) rhs;

(*The meaning of an entry is its right-hand side with the type abbreviations expanded: what is
  compared and what is printed.  The arguments of a use come in afterwards: they may hold what
  is not yet read*)
fun expanded thy = map_rhs (Sign.certify_typ thy);

fun same_meaning thy (e1: entry, e2: entry) =
  length (#params e1) = length (#params e2) andalso
    (#rhs e1 = #rhs e2 orelse #rhs (expanded thy e1) = #rhs (expanded thy e2));

(*the meaning at arguments, as printed; a type parameter not inferred yet prints as "_"*)
fun string_of_meaning ctxt e arguments =
  instance (expanded (Proof_Context.theory_of ctxt) e) arguments
  |> Term.map_atyps (fn T => if Type_Infer.is_paramT T then dummyT else T)
  |> Syntax.string_of_typ ctxt;

(*the meaning with the parameters as they were written*)
fun meaning thy (e as {params, ...}: entry) =
  string_of_meaning (Syntax.init_pretty_global thy) e (map (fn a => TFree (a, [])) params);


(** the entries of the theory **)

structure Data = Theory_Data
(
  (*own: what a concept declares, by concept and key; keys: the concepts that declare a key*)
  type T =
   {own: entry Superseding.versions Symtab.table Symtab.table,
    keys: string list Symtab.table};
  val empty = {own = Symtab.empty, keys = Symtab.empty};
  fun merge ({own, keys}, {own = own', keys = keys'}) =
   {own = Symtab.join (K (Symtab.join (K Superseding.merge))) (own, own'),
    keys = Symtab.merge_list (op =) (keys, keys')};
);

fun versions (data: Data.T) name key =
  (case Symtab.lookup (#own data) name of
    SOME tab => the_default Superseding.empty (Symtab.lookup tab key)
  | NONE => Superseding.empty);

(*the entries of a key that a concept has declared and that count: more than one only after a
  merge of theories that have each declared the key*)
fun own_entries data name key = Superseding.counting (versions data name key);

val no_keys = Symtab.is_empty o #keys o Data.get;
fun is_key thy = Symtab.defined (#keys (Data.get thy));
fun declaring thy = Symtab.lookup_list (#keys (Data.get thy));


(** the table of a concept **)

(*The entries of a key in the tables of the concepts, each at the type parameters of its
  concept.  A concept with a type of its own that has entries of its own has these only.
  Otherwise the entries are its own and those of its sources; but where the concept above has
  the key, only the sources on that type contribute.  Entries that mean different types all
  stay: reading the key is an error then.  obtained: without the entries of the concept's own*)
fun entries parts (data: Data.T) key =
  let
    val memo = Unsynchronized.ref (Symtab.empty: entry list Symtab.table);
    fun obtained name =
      (case Symtab.lookup parts name of
        NONE => []
      | SOME ({above, sources, ...}: part) =>
          let val blocked = (case above of SOME O => not (null (table O)) | NONE => false) in
            sources |> maps (fn {concept = D, inst, level, ...} =>
              if blocked andalso not level then [] else map (at inst) (table D))
          end)
    and table name =
      (case Symtab.lookup (! memo) name of
        SOME es => es
      | NONE =>
          let
            val own = own_entries data name key;
            val owns_type =
              (case Symtab.lookup parts name of
                SOME {owner, ...} => owner = name
              | NONE => false);
            val es =
              if owns_type andalso not (null own) then own
              else
                distinct (fn (e1: entry, e2: entry) => #id e1 = #id e2 andalso #rhs e1 = #rhs e2)
                  (own @ obtained name);
            val _ = Unsynchronized.change memo (Symtab.update (name, es));
          in es end);
  in {table = table, obtained = obtained} end;

fun lookup thy name key = #table (entries (Parts.get thy) (Data.get thy) key) name;


(** declaring **)

(*the texts: the entry that a new one clashes with, what more is to be said of its concept, and
  the lines between.  The entry is printed as its concept has declared it: there the
  parameters of the user and the type parameters of the concept have different names*)
fun already_bound thy data (new: entry) (old: entry) more lines =
  let
    val declared =
      own_entries data (#concept old) (#key old)
      |> find_first (fn e => #id e = #id old)
      |> the_default old;
  in
    error (cat_lines
      (("The type name " ^ quote (#key new) ^ Position.here (#pos new) ^
        " is already bound to the type " ^ quote (meaning thy declared) ^ " in concept " ^
        quote (Long_Name.base_name (#concept old)) ^ more) :: lines @
        ["Please use a different name"]))
  end;

(*A new short name of a concept.  It is refused where it is the name of the type of a concept;
  where the concept has declared it in this theory; where a concept without a type of its own,
  this one or one that has declared the name, would obtain it with another meaning than its
  own; where another concept on the same type has declared it with another meaning for
  structures that both concepts can have.  In a later theory it supersedes what the concept has
  declared before.  What only the headers of concepts bring together is left to the reading*)
fun register_type_key {concept = name, key = b, params, rhs, abbreviation} thy =
  let
    val key = Binding.name_of b;
    val pos = Binding.pos_of b;
    val parts = Parts.get thy;
    fun the_part c = the (Symtab.lookup parts c);
    val data = Data.get thy;
    val {args, scheme, owner, ...} = the_part name;
    val bname = Long_Name.base_name name;

    val _ =
      (case Concept_Type.get_info thy (Sign.intern_type thy key) of
        SOME _ =>
          error ("The type name " ^ quote key ^ Position.here pos ^
            " is already the name of a concept and of its type\nPlease use a different name")
      | NONE => ());

    (*the user's parameters by position, the type parameters with the sorts of the concept*)
    val rhs' = rhs |> Term.map_atyps (fn TFree (a, _) =>
        (case find_index (fn a' => a' = a) params of
          ~1 =>
            (case AList.lookup (op =) args a of
              SOME sort => TFree (a, sort)
            | NONE =>
                raise TYPE ("register_type_key: neither a parameter nor a type parameter of " ^
                  quote name, [rhs], []))
        | i => param i)
      | T => T);
    fun make id : entry =
      {concept = name, key = key, params = params, rhs = rhs', abbreviation = abbreviation,
       pos = pos, id = id};

    val old_versions = versions data name key;
    val (new, new_versions) = Superseding.declare thy make old_versions;
    val _ =
      (case Superseding.declared_in thy old_versions of
        old :: _ => already_bound thy data new old "" []
      | [] => ());

    val data' : Data.T =
     {own =
        Symtab.map_default (name, Symtab.empty) (Symtab.update (key, new_versions)) (#own data),
      keys = Symtab.insert_list (op =) (key, name) (#keys data)};
    val {obtained, ...} = entries parts data' key;
    val declarers = Symtab.lookup_list (#keys data') key;

    (*a concept without a type of its own does not change the meaning of what it obtains:
      this concept, and each such concept that has declared the key and now obtains the new
      entry*)
    fun check_refinement R =
      if #owner (the_part R) = R then ()
      else
        (case own_entries data' R key of
          [] => ()
        | own as mine :: _ =>
            let
              val others =
                obtained R |> filter_out (fn e => exists (fn e' => same_meaning thy (e', e)) own);
            in
              if R = name then
                (case others of
                  [] => ()
                | old :: _ =>
                    already_bound thy data' new old ""
                      ["Concept " ^ quote bname ^
                        " inherits this name and cannot define it again"])
              else if exists (fn e => #id e = #id new) others then
                already_bound thy data' new mine
                  (", which inherits the names of concept " ^ quote bname) []
              else ()
            end);
    val _ = List.app check_refinement declarers;

    (*two concepts on one type that both declare the key agree where the types of their
      structures overlap: the type parameters of the two apart, the user's parameters shared*)
    fun apart i = Term.map_atyps (fn TFree (a, sort) => TVar ((a, i), sort) | T => T);
    fun check_same_type other =
      if other = name orelse #owner (the_part other) <> owner then ()
      else
        (case
          try (Sign.typ_unify thy (apart 1 scheme, apart 2 (#scheme (the_part other))))
            (Vartab.empty, 2)
         of
          NONE => ()
        | SOME (tyenv, _) =>
            let
              fun on i = map_rhs (Envir.norm_type tyenv o apart i);
              (*the type of the structures that both concepts apply to*)
              val common = Envir.norm_type tyenv (apart 1 scheme);
              val vars = rev (Term.add_tvarsT common []);
              val frozen =
                Term.typ_subst_TVars
                  (map #1 vars ~~ map (fn a => TFree (a, [])) (Name.invent Name.context Name.aT
                    (length vars))) common;
            in
              (case
                own_entries data' other key
                |> filter_out (fn e => same_meaning thy (on 1 new, on 2 e))
               of
                [] => ()
              | old :: _ =>
                  already_bound thy data' new old ""
                    ["Concepts " ^ quote (Long_Name.base_name other) ^ " and " ^ quote bname ^
                      " both apply to structures of the type " ^
                      quote (Syntax.string_of_typ_global thy frozen) ^
                      ", and on that type a name must have only one binding"])
            end);
    val _ = List.app check_same_type declarers;
  in (new, Data.put data' thy) end;

end;
