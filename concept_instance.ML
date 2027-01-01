(*  Title:      concept_instance.ML

The commands on instances: concept_instance, satisfies_concept_axioms, concept_family,
print_instances_of_concept and print_instances_of_family.  Here are their syntax, the families,
the declaration of an instance and what is printed of the instances.
*)

signature CONCEPT_INSTANCE =
sig
  type spec =
   {name: binding, concept: string, others: (string * bool) option,
    where_: (Concept_Package.clause * bool) list, rewrites: (Attrib.binding * string) list,
    if_: (Attrib.binding * string) list, for_: (binding * string option * mixfix) list}
  val spec: spec parser
  val instance_cmd: spec -> local_theory -> Proof.state
  val axioms_cmd: local_theory -> Proof.state
  val waiting_here: Context.generic -> string list
  datatype assigned = Clause of int | Member of string
  val equalities_of: Proof.context ->
    {path: string list, stored: assigned, given: int, routes: (string * string) option} list list
  val is_family: theory -> string -> bool
  val declare_family: binding -> theory -> theory
  val members_of_family: theory -> string -> string list
  val instances_of_concept: theory -> string -> Concept_Type.instance list
  val instances_of_family: theory -> string -> Concept_Type.instance list
  val names_of_concept: Proof.context -> string -> string list
  val names_of_family: Proof.context -> string -> string list
  val instance_named: theory -> xstring -> string option
  val host_of: string -> local_theory -> (string * term) option
  val host_concept: theory -> string -> string option
  val instance_elements: theory -> string ->
    {segments: string list, fixes: (string * typ) list, term: term, rule: thm, axiom: binding}
  val instance_term_and_concept: theory -> string -> term * string
  val instance_block: theory -> string -> Concept_Package.block
  val concept_of_constant: theory -> string -> string option
  datatype if_clause = Structure_Clause of Concept_Type.parent | Proposition_Clause of term
  type declared_instance =
   {name: string, theory: string, pos: Position.T, host: string option,
    concept: Concept_Type.parent, if_: (string * if_clause) list, for_: term list}
  val declared_instances: theory -> declared_instance list
  type declared = {name: string, binding: binding, theorem: thm, has_rewrites: bool}
  structure Declared: HOOKS where type arg = declared and type state = local_theory
  structure Link_Reading: HOOKS where type arg = unit and type state = Proof.context
  structure Value_Reading: HOOKS where type arg = int list and type state = Proof.context
  structure Defined: HOOKS where type arg = string and type state = local_theory
end;

structure Concept_Instance: CONCEPT_INSTANCE =
struct

(** syntax **)

(*the approved text*)
val instance_syntax =
  Concept_Package.bad_syntax "concept_instance"
   ["  concept_instance int: group where carrier = \"UNIV\"  mult = \"(+)\"  one = \"0\"" ^
      "  inv = \"uminus\"",
    "  concept_instance (in group) sub: group",
    "    where carrier = H (transparent)",
    "          mult = mult (transparent)",
    "          one = one (transparent)",
    "          inv = inv (transparent)",
    "    if closed: \"\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> " ^
      "x * y \<in> H\" and one_in: \"\<one> \<in> H\"",
    "    for H :: \"'a set\"",
    "Every if clause has a name"];

(*the approved texts*)
val family_syntax = Concept_Package.bad_syntax "concept_family" ["  concept_family int"];
val of_concept_syntax =
  Concept_Package.bad_syntax "print_instances_of_concept" ["  print_instances_of_concept group"];
val of_family_syntax =
  Concept_Package.bad_syntax "print_instances_of_family" ["  print_instances_of_family int"];


(* concept_instance *)

(*what follows the command and its target.  concept: the type naming it, as written; others:
  the term after =, short for the clause others = term; where_: each clause path = "term";
  each with whether it is marked (transparent); if_: each with its name and attributes, and one
  string, a type or a proposition, which only reading tells apart*)
type spec =
 {name: binding, concept: string, others: (string * bool) option,
  where_: (Concept_Package.clause * bool) list, rewrites: (Attrib.binding * string) list,
  if_: (Attrib.binding * string) list, for_: (binding * string option * mixfix) list};

local

fun cut parser = Concept_Package.cut_with instance_syntax parser;

(*(transparent) after the term of a clause: whether it is there.  transparent is no keyword,
  as sequential in function (sequential).  After ( transparent, ) must follow; any other
  parenthesis is left to the end of the command, where it is no syntax of the command*)
val transparent =
  Scan.optional (Parse.$$$ "(" |-- Parse.reserved "transparent" --| cut (Parse.$$$ ")") >> K true)
    false;

(*as in a header, a path not followed by = is no clause*)
val where_clause =
  Concept_Package.path -- (Parse.$$$ "=" |-- cut Parse.term) -- transparent;

val rewrite = Parse_Spec.opt_thm_name ":" -- cut Parse.prop;

(*a proposition or a type, with (structure) after it or not.  Anything else in parentheses
  after it, (is ...) among it, is left to the end of the command, where it is no syntax of the
  command; after (structure) that is left too, and the error is at (structure)*)
val if_prop =
  Parse.marked_prop --| Scan.unless (Parse.$$$ "(") (Scan.succeed ()) || Parse.prop;

val if_clause =
  cut Concept_Package.name -- Parse.opt_attribs --| cut (Parse.$$$ ":") -- cut if_prop;

in

(*the clauses in their one order, each at most once, up to the end of the command*)
val spec: spec parser =
  cut Concept_Package.name --| cut (Parse.$$$ ":") -- cut Parse.typ --
  Scan.option (Parse.$$$ "=" |-- cut Parse.term -- transparent) --
  Scan.optional (Parse.where_ |-- cut (Scan.repeat1 where_clause)) [] --
  Scan.optional (Parse.$$$ "rewrites" |-- Parse.and_list1 rewrite) [] --
  Scan.optional (Parse.$$$ "if" |-- Parse.and_list1 if_clause) [] --
  Parse.for_fixes --| cut (Scan.ahead Parse.eof)
  >> (fn ((((((b, D), others), where_), rewrites), if_), for_) =>
    {name = b, concept = D, others = others, where_ = where_, rewrites = rewrites, if_ = if_,
     for_ = for_});

end;

(*the names that an instance of concept D binds by itself, among them the names of the
  equations of its fields, by the fields of D whose path is one word (6.4, 7.5)*)
fun check_reserved thy D ({rewrites, if_, ...}: spec) =
  let
    val fields =
      map_filter (fn {name, parent = NONE, ...}: Concept_Type.component => SOME name | _ => NONE)
        (Concept_Type.components thy D);
    val assumptions = map (#1 o #1) if_;
    val equations = map (#1 o #1) rewrites;
  in
    List.app (Concept_Package.check_reserved_name "an assumption"
      (["ambient", "rewrites", "of_concept"] @ fields)) assumptions;
    List.app (Concept_Package.check_reserved_name "a rewrite equation" ("rewrites" :: fields))
      equations
  end;

(*a where clause path = t as the texts quote it, t as written*)
fun written_clause path t = space_implode "." path ^ " = " ^ t;



(** the declarations **)

(*an if clause as it is written: the concept that a structure clause names, with the type
  arguments written, those with _ as inferred; or the proposition, as it is read*)
datatype if_clause = Structure_Clause of Concept_Type.parent | Proposition_Clause of term;

(*What a declaration says as it is written, over its parameters, which are those of the
  instance: host: the concept of an instance in a concept; concept: the concept declared, with
  its type arguments as read; if_: the if clauses, each by its name; for_: the for variables;
  all in the order written*)
type written =
 {host: string option, concept: Concept_Type.parent, if_: (string * if_clause) list,
  for_: term list};

(*a declaration as it is written, for those who print it (zone A's print_concept, the search).
  name: the constant, or a.D for a member that defines no constant; theory: the long name of
  the theory that declares it; pos: that of its name*)
type declared_instance =
 {name: string, theory: string, pos: Position.T, host: string option,
  concept: Concept_Type.parent, if_: (string * if_clause) list, for_: term list};

(*What the context of an instance is opened from, by the name of the instance.  path: the
  segments of its binding, under which its facts are stored on top of the naming of the theory
  that declares it; the full name of its constant does not tell them where that naming has a
  path of its own.  theorem: what gives its concept fact.  declared: the declaration as it is
  written*)
structure Declarations = Theory_Data
(
  type T =
    {path: string list, theorem: Concept_Type.stored, declared: declared_instance} Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.merge (K true);
);

(*the declarations of the instances, by their names*)
fun declared_instances thy = map (#declared o #2) (Symtab.dest (Declarations.get thy));

(*for the context of an instance, at its declaration: the prefix of its facts, for the lookup
  chain, and what the context is opened from; with the declaration as it is written*)
fun keep_for_context name b theorem ({host, concept, if_, for_}: written) thy =
  let
    val path = Long_Name.explode (Binding.long_name_of b);
    val declared =
      {name = name, theory = Context.theory_long_name thy, pos = Binding.pos_of b, host = host,
       concept = concept, if_ = if_, for_ = for_};
  in
    thy
    |> Concept_Package.record_prefix name path
    |> Declarations.map (Symtab.update (name,
        {path = path, theorem = Concept_Type.store theorem, declared = declared}))
  end;

(*an instance declared, for the import (zone E), whose file is loaded after this one.  name: the
  constant, or a.D for a member that defines no constant; binding: that of its facts, at the
  declaration; theorem: what gives its concept fact; has_rewrites: at least one equation of
  rewrites was kept*)
type declared = {name: string, binding: binding, theorem: thm, has_rewrites: bool};
structure Declared = Hooks(type arg = declared type state = local_theory);

(*the context in which the batch of the declaration is read with its links, until the last
  reading, made on top of Value_Reading's: zone D's, whose file is loaded after this one, where
  a reading that types leave open reads (CONCEPT_DESIGN_C_INSTANCE.md 4)*)
structure Link_Reading = Hooks(type arg = unit type state = Proof.context);

(*the context of every reading of the batch of the declaration, with Link_Reading's on top of it
  for the readings with links, until the last: zone D's, in which each value is a statement of
  its own for the marks written in it (CONCEPT_DESIGN_D_NOTATION.md 4.6); arg: the indices of
  the values in the batch*)
structure Value_Reading = Hooks(type arg = int list type state = Proof.context);

(*the constant of an instance defined, before its obligation is stated: zone D checks its name
  there (CONCEPT_DESIGN_C_INSTANCE.md 7.2)*)
structure Defined = Hooks(type arg = string type state = local_theory);

(*the end of a declaration, after its facts and the equations of its rewrites are stored: what
  its context is opened from is kept, with the declaration as it is written, its rule goes into
  the intro table and its theorem is activated, then the hooks run; the copies of the import
  need all of these*)
fun declared rule written (arg as {name, binding = b, theorem, ...}: declared) =
  Local_Theory.raw_theory
    (keep_for_context name b theorem written #>
     Concept_Reasoner.add_instance_entries (Binding.pos_of b) {rule = rule, theorem = theorem}) #>
  (fn lthy => Declared.invoke (Context.Proof lthy) arg lthy);


(** families **)

(*the qualifiers declared as families.  A family is known by its name as written: two theories
  that each declare it mean the same one*)
structure Families = Theory_Data
(
  type T = Symset.T;
  val empty = Symset.empty;
  val merge = Symset.merge;
);

fun is_family thy a = Symset.member (Families.get thy) a;

(*the global instances outside any family that are named a: the binding of such an instance
  is this name alone*)
fun plain_instances thy a =
  Concept_Type.instances thy |> filter (fn {name, family, ...}: Concept_Type.instance =>
    is_none family andalso
    Option.map #path (Symtab.lookup (Declarations.get thy) name) = SOME [a]);

(*a name that is a family already stays one, and nothing is checked; the approved texts*)
fun declare_family b thy =
  let
    val a = Binding.name_of b;
    val consts = Sign.const_space thy;
    fun here ({name, ...}: Concept_Type.instance) =
      quote a ^ Position.here (Name_Space.the_entry_pos consts name);
    fun theory_of ({name, ...}: Concept_Type.instance) =
      Name_Space.theory_name {long = false} consts name;
    fun concept_of ({concept = (_, D), ...}: Concept_Type.instance) = Long_Name.base_name D;
    val cannot = "Cannot declare the family " ^ quote a ^ Position.here (Binding.pos_of b);
    val another = "Please use another name for the family";
    fun clash [] = ()
      | clash [i] =
          let
            val head =
              cannot ^ " because " ^ here i ^ " is already an instance of " ^
                quote (concept_of i);
          in
            if theory_of i = Context.theory_base_name thy then
              error (head ^ "\nPlease declare the family before that instance, and the instance " ^
                "will be named " ^ quote (a ^ "." ^ concept_of i) ^ ". Or use another name " ^
                "for the family")
            else error (head ^ ", defined in " ^ quote (theory_of i) ^ "\n" ^ another)
          end
      | clash clashes =
          error (cat_lines
            ((cannot ^ " because " ^ string_of_int (length clashes) ^
                " instances are already named " ^ quote a ^ ":") ::
              map (fn i =>
                "  " ^ here i ^ " defined in " ^ quote (theory_of i) ^ " as an instance of " ^
                  quote (concept_of i)) clashes @
              [another]));
  in
    if is_family thy a then thy
    else
      (Concept_Package.check_family_name b (Proof_Context.init_global thy);
       clash (plain_instances thy a);
       Families.map (Symset.insert a) thy)
  end;

val _ =
  Outer_Syntax.command \<^command_keyword>\<open>concept_family\<close>
    "declare a family of instances"
    (Concept_Package.cut_with family_syntax Concept_Package.name --| Concept_Package.cut_with family_syntax (Scan.ahead Parse.eof)
      >> (Toplevel.theory o declare_family));


(* the members *)

(*the name of a member as it is written, by its concept or by its constant*)
val member_name = Concept_Type.member_name;

fun members_of_family thy a =
  fold (fn (name, {family, ...}: Concept_Type.member) => family = a ? cons name)
    (Concept_Type.members thy) [];

(*the members of a family that have a constant*)
fun instances_of_family thy a =
  Concept_Type.instances thy
  |> filter (fn {family, ...}: Concept_Type.instance => family = SOME a);

(*the constant of the member that a member that defines no constant continues; none for any
  other name*)
fun continued_of thy name =
  (case Concept_Type.get_member thy name of
    SOME {head = Concept_Type.Continued c, ...} => SOME c
  | _ => NONE);

(*a concept without a type of its own*)
fun refinement thy D = #owner (Concept_Type.the_info thy D) <> D;

(*a concept at its own type arguments*)
fun own_parent thy C = (map TFree (#args (Concept_Type.the_info thy C)), C);

(*the concepts owning a type along the major chain of a concept, from its own toward the root*)
fun layers thy C = Concept_Type.layers_of thy (own_parent thy C);

(*a where path in a declaration of the concept D that walks the major chain only: the view that
  it gives as a whole, by the concept owning its type, and the number of its steps; none for any
  other path*)
fun major_walk thy D path =
  (case Concept_Type.walk_path thy (own_parent thy D) path of
    SOME {view = SOME (_, C), major, steps} =>
      if forall I major then SOME (#owner (Concept_Type.the_info thy C), steps) else NONE
  | _ => NONE);

(*where a new member stands: apart from the other members, or continuing the member that
  provides this view of its major chain by a constant of the type of the view*)
datatype place = Apart | Continues of {layer: string, member: string};

(*The place of a new member of the family a, of the concept D: the judgements of 5.6 in their
  order, with the approved texts.  A refinement continues the member of its own type; a
  concept owning its type, the member of the nearest view of its major chain that the family
  provides*)
fun place thy a pos D =
  let
    val xname = member_name a D;
    val cannot = "Cannot define " ^ quote xname ^ Position.here pos;
    val query = {family = a, concept = D};
    fun base layer = quote (member_name a layer);
    (*a view that a deeper member provides: by a clause of its declaration whose path walks the
      major chain only, the first written of those of the fewest steps (sort is stable), or by
      values of its own*)
    fun deeper layer provider =
      let
        val other = quote (member_name a provider);
        val l = Long_Name.base_name layer;
        val taken =
          Concept_Type.get_member thy (member_name a provider)
          |> Option.mapPartial (fn {concept = C, pos = pos', major_clauses, ...} =>
            major_clauses
            |> map_filter (fn clause as (path, _) =>
                (case major_walk thy C path of
                  SOME (view, steps) =>
                    if member (op =) (layers thy view) layer then SOME (steps, clause) else NONE
                | NONE => NONE))
            |> sort (int_ord o apply2 #1) |> try hd
            |> Option.map (pair pos' o #2));
      in
        (case taken of
          SOME (pos', (path, t)) =>
            error (cat_lines
             [cannot ^ " because " ^ other ^ Position.here pos' ^ " takes its " ^ l ^
                " part from " ^ quote t ^ ", but the " ^ l ^ " part must be " ^ base layer ^
                " so that " ^ quote xname ^ " can share it",
              "You must define " ^ base layer ^ " first, and then define " ^ other ^
                " without " ^ quote (written_clause path t) ^ ": " ^ other ^
                " will then take its " ^ l ^ " part from " ^ base layer])
        | NONE =>
            error (cannot ^ ". You must define " ^ base layer ^ " before " ^ other ^
              " to serve as the common base of " ^ quote xname ^ " and " ^ other))
      end;
    fun continues ({layer, member, exact}: Concept_Type.covering) =
      if exact then Continues {layer = layer, member = member} else deeper layer member;
    val _ =
      is_some (Concept_Type.get_member thy xname) andalso
        error (cannot ^ " because it has already been defined");
    val (layer, own) = Concept_Type.own_layer thy query;
  in
    if layer <> D then
      (case own of
        SOME covering => continues covering
      | NONE =>
          error (cannot ^ " because the family " ^ quote a ^ " has no " ^ base layer ^
            " yet. Please define " ^ base layer ^ " first"))
    else
      (case own of
        SOME {member, ...} =>
          error (cannot ^ " because " ^ quote (member_name a member) ^
            " has already provided " ^ quote (Long_Name.base_name D))
      | NONE =>
          (case Concept_Type.covered_layer thy query of
            SOME covering => continues covering
          | NONE => Apart))
  end;

(*a member has the parameters of the member that it continues, by their names in their order:
  the approved texts*)
fun check_parameters a pos D layer member names names' =
  if names = names' then ()
  else
    let
      val xname = member_name a D and pname = member_name a member;
      fun has name xs =
        "  " ^ quote name ^ " has " ^
          (case xs of
            [] => "no parameters"
          | [x] => "the parameter " ^ quote x
          | _ => "the parameters " ^ commas (map quote xs));
    in
      error (cat_lines
       ["Cannot define " ^ quote xname ^ Position.here pos ^ ": it must take its " ^
          Long_Name.base_name layer ^ " part from " ^ quote pname ^ ", so it must have " ^
          (case names of
            [] => "no parameters"
          | [_] => "the same parameter"
          | _ => "the same parameters in the same order"),
        has pname names, has xname names'])
    end;




(** the declaration of an instance **)

(* reading (step 1) *)

(*an instance as users write it: the constant of an instance, or a member of a family that
  defines no constant, which is its name as written*)
fun extern_instance ctxt x =
  if is_some (Concept_Type.get_instance (Proof_Context.theory_of ctxt) x)
  then Proof_Context.extern_const ctxt x else x;

(*the concept whose block a local theory is, with the structure of the block; none for a
  theory.  The command named cmd stands nowhere else: the approved texts, at the command*)
fun host_of cmd lthy =
  let
    fun cannot place =
      error (cmd ^ Position.here (Position.thread_data ()) ^ " cannot be used " ^ place);
    fun inside kind name = cannot ("inside the " ^ kind ^ " " ^ quote (Locale.extern lthy name));
  in
    if Local_Theory.level lthy > 1 then cannot "inside an unnamed context"
    else if Named_Target.is_theory lthy then NONE
    else
      (case
        (Named_Target.class_of lthy, Named_Target.locale_of lthy, Concept_Package.place_of lthy)
       of
        (SOME c, _, _) => inside "class" c
      | (NONE, SOME l, _) => inside "locale" l
      | (NONE, NONE, Concept_Package.In_Concept C) =>
          SOME (C, Free ("\<S>", Proof_Context.infer_type lthy ("\<S>", dummyT)))
      | (NONE, NONE, Concept_Package.In_Instance x) =>
          cannot ("inside the context of the instance " ^ quote (extern_instance lthy x))
      | (NONE, NONE, Concept_Package.Outside) => cannot "in this context")
  end;

(*a text as it is written; and in quotes, with its position after the closing quote*)
fun as_written s = Input.string_of (Syntax.read_input s);
fun quoted s =
  let val source = Syntax.read_input s
  in quote (Input.string_of source) ^ Position.here (Input.pos_of source) end;

(*the approved text for the user's own abbreviation c of the type of a concept, at the clause
  cited; shown: a type name of that concept, as an example of what to write*)
fun no_concept_named cite c shown =
  error (cite ^ " seems to refer to a concept, but no concept is named " ^
    quote (Long_Name.base_name c) ^ ". Please write the type name of the concept you mean, such as " ^
    quote shown);

(*the user's own abbreviation c of the type of a concept, as the type T is written: it would
  name the concept C owning the type that it expands to; with that type*)
fun abbreviation_of ctxt T =
  let val T' = Proof_Context.cert_typ ctxt T in
    (case (T, Concept_Type.owner_of_type (Proof_Context.theory_of ctxt) T') of
      (Type (c, _), SOME (C, _)) => SOME (c, C, T')
    | _ => NONE)
  end;

(*the text for what names no concept: as it is written, in quotes, with its position*)
fun unknown_concept written = error ("Unknown concept " ^ written);

(*The concept D of the declaration of the instance b, as its type is written; a name alone
  reads as _ for each type argument, which read_spec leaves to type inference.  Written type
  arguments that do not meet the sorts of the concept get Isabelle's type error, as in an if
  clause.  A name that is no type gets the error of Isabelle.  Of the types that name no concept
  as they are written, the user's own abbreviation of the type of a concept has the text of an if
  clause; any other is an unknown concept*)
fun read_concept ctxt b s : Concept_Type.parent =
  let
    val thy = Proof_Context.theory_of ctxt;
    val alone = Long_Name.is_identifier (as_written s);
    val T =
      if alone then Proof_Context.read_type_name {proper = true, strict = false} ctxt s
      else Proof_Context.read_typ_abbrev ctxt s;
  in
    (case Concept_Package.dest_written thy T of
      SOME (Ts, D) =>
        if alone then (map (K dummyT) (#args (Concept_Type.the_info thy D)), D)
        else
          let
            val _ =
              Syntax.check_term ctxt (Const (D, Proof_Context.cert_typ ctxt T --> HOLogic.boolT));
          in (map (Proof_Context.cert_typ ctxt) Ts, D) end
    | NONE =>
        (case abbreviation_of ctxt T of
          SOME (c, C, T') =>
            no_concept_named (Binding.name_of b ^ ": " ^ quoted s) c
              (if alone then Proof_Context.extern_type ctxt C else Syntax.string_of_typ ctxt T')
        | NONE => unknown_concept (quoted s)))
  end;

(*what an if clause says: a structure of this type of which this concept holds, the name of the
  clause being that of the structure, the type as it is written, and the concept with its type
  arguments as written; or a proposition, as it is written*)
datatype condition = Structure of typ * Concept_Type.parent | Stated of string;

(*an if clause is read as a type first, and as a proposition where it is none.  The type names
  a concept as it is written.  The trial reading is not visible: a proposition is reported only
  as a proposition.  The approved texts*)
fun read_if ctxt (a, s) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val clause = Binding.name_of a ^ ": " ^ quoted s;
  in
    (case try (Proof_Context.read_typ_abbrev (Context_Position.set_visible false ctxt)) s of
      NONE => Stated s
    | SOME _ =>
        let val T = Proof_Context.read_typ_abbrev ctxt s in
          (case Concept_Package.dest_written thy T of
            SOME (Ts, C) => Structure (T, (map (Proof_Context.cert_typ ctxt) Ts, C))
          | NONE =>
              (case abbreviation_of ctxt T of
                SOME (c, _, T') => no_concept_named clause c (Syntax.string_of_typ ctxt T')
              | NONE =>
                  error (clause ^ " is not a valid assumption. If you meant to declare a " ^
                    "variable, write: for " ^ Binding.name_of a ^ " :: " ^ quote (as_written s))))
        end)
  end;

(*the concept that a term is of the type of, at type arguments of its own: parameters of type
  inference from the index i on, with the next free index.  The term is read by itself for
  its type; none for a term of another type*)
fun own_concept ctxt t i =
  let val thy = Proof_Context.theory_of ctxt in
    (case
      Option.mapPartial (Concept_Type.owner_of_type thy)
        (try (fastype_of o Syntax.check_term ctxt) t)
     of
      SOME (C, _) =>
        let val {args, ...} = Concept_Type.the_info thy C
        in (SOME (map_index (fn (j, a) => Type_Infer.param (i + j) a) args, C), i + length args) end
    | NONE => (NONE, i))
  end;

(*the concept of the structure that a constant is: for the constant of an instance, the concept
  of its declaration; for the constant of a view, the parent that the view gives.  Zone D's
  reading of a structure term where a proposition stands calls it
  (CONCEPT_DESIGN_C_INSTANCE.md 12)*)
fun concept_of_constant thy c =
  (case Concept_Type.get_instance thy c of
    SOME {concept = (_, D), ...} => SOME D
  | NONE =>
      Concept_Type.view_concept thy c |> Option.mapPartial (fn C =>
        find_first (fn {name, ...}: Concept_Type.view => name = c)
          (#views (Concept_Type.the_info thy C))
        |> Option.map (#2 o #parent)));

(*the member c of a family on the parameters xs as it takes them, constrained to the type that
  the concept p_D has at the layer: a term for type inference*)
fun member_on thy layer p_D c xs =
  Type.constraint (the (Concept_Type.part_type thy layer p_D))
    (list_comb (Const (c, dummyT),
      map (Term.map_types (K dummyT)) (Concept_Type.passed_to thy c xs)));

(*a member of a family.  continued: the member that it continues, with the view;
  major_clauses: the clauses of the declaration whose path walks the major chain only, each by
  its path and its term as they are written*)
type membership =
 {family: string, continued: (string * Concept_Type.instance) option,
  major_clauses: (string list * string) list};

(*What a declaration says.  context: the local theory of the command with the parameters fixed
  at their types; binding: the name of the instance, under that of the host, or that of a
  member of a family, by its family and its concept; host: the concept of an instance in a
  concept, with its structure; params: the structure of the host, then the structures of the
  if clauses in the order written, then the for variables; conditions: the if clauses as
  propositions, each with its name and attributes, in the order written; written: the
  declaration as it is written; clauses: each where clause, by the position under which the type
  layer records what it gives, a source or the value of a component, as the texts quote it.
  The context holds the marks of the declaration: every later reading of it is made from this
  context.  remake: the same context made in another local theory of the same place, for
  satisfies_concept_axioms: a context does not pass from one command to another.  numbers: for
  each of wheres, its number among the clauses as written, the term after = first*)
type reading =
 {context: Proof.context, remake: local_theory -> Proof.context, binding: binding,
  host: (string * term) option,
  concept: Concept_Type.parent, params: term list, conditions: (Attrib.binding * term) list,
  wheres: Concept_Type.wheres, numbers: int list, written: written,
  clauses: (Position.T * string) list,
  member: membership option};

fun read_spec (spec as {name = b, concept, others, where_, if_, for_, ...}: spec) lthy : reading =
  let
    val thy = Proof_Context.theory_of lthy;
    val host = host_of "concept_instance" lthy;
    val pos = Binding.pos_of b;
    val (written_D, D) = read_concept lthy b concept;
    (*type arguments not all written in full are parameters of type inference, of the sorts of
      the type parameters; what is written constrains them*)
    val args_D =
      if exists Concept_Type.has_dummy written_D
      then map_index (uncurry Type_Infer.param) (#args (Concept_Type.the_info thy D))
      else written_D;
    val _ = check_reserved thy D spec;
    (*an instance of a theory by the name of a family is a member of it, named by the family
      and the concept*)
    val family =
      if is_none host andalso is_family thy (Binding.name_of b) then SOME (Binding.name_of b)
      else NONE;
    val b' =
      (case (host, family) of
        (SOME (C, _), _) => Binding.qualify true (Long_Name.base_name C) b
      | (NONE, SOME a) => Binding.qualify true a (Binding.make (Long_Name.base_name D, pos))
      | (NONE, NONE) => b);
    (*the checks of names (A plan 2.6), on the name as written: an instance that is no member
      of a family has no name of a concept; one in a concept is a constant and a fact under the
      name of the concept*)
    val _ = if is_none family then Concept_Package.check_instance_name b lthy else ();
    val _ =
      host |> Option.app (fn (C, _) =>
        (Concept_Package.check_constant C b lthy; Concept_Package.check_fact_name C b lthy));
    val continued =
      (case Option.map (fn a => place thy a pos D) family of
        SOME (Continues {layer, member}) =>
          SOME (layer, the (Concept_Type.get_instance thy member))
      | _ => NONE);
    (*the term after = is the clause others = term, in front of the clauses written: its
      position is that of the term.  Each clause with whether it is marked (transparent)*)
    val marked_clauses =
      the_list (others |> Option.map (fn (t, mark) =>
        (([("others", Input.pos_of (Syntax.read_input t))], t), mark))) @
      where_;
    val clauses = map #1 marked_clauses;
    (*a clause path = term by the position of the last name of its path, as the type layer
      records it*)
    val clause_texts =
      map (fn (path, t) =>
        (#2 (List.last path), quote (written_clause (map #1 path) (as_written t)))) clauses;

    (* the parameters *)

    val (for_plain, for_marked) = Proof_Context.take_structure_vars lthy for_;
    (*read once: remake fixes them again as read*)
    val for_read = #1 (fold_map Proof_Context.read_var for_plain lthy);
    val (for_names, ctxt1) = Proof_Context.add_fixes for_read lthy;
    val ifs = map (fn ((a, _), s) => (a, read_if ctxt1 (a, s))) if_;
    val _ =
      Concept_Package.check_assumption_names
        (ifs |> map (fn (a, Structure (_, (_, C))) =>
            (a, [Long_Name.base_name C ^ " " ^ Binding.name_of a])
          | (a, Stated s) => (a, [as_written s])));
    val structures =
      map_filter (fn (a, Structure (T, _)) => SOME (a, Proof_Context.cert_typ ctxt1 T) | _ => NONE)
        ifs;
    val structure_vars = map (fn (a, T) => (a, SOME T, NoSyn)) structures;
    val (structure_names, ctxt2) = Proof_Context.add_fixes structure_vars ctxt1;
    val Ks = map2 (fn x => fn (_, T) => Free (x, T)) structure_names structures;
    (*the marks on the parameters, in the order of reading (marks plan 4.1): the structures of
      the if clauses with (structure), then the for variables with it; each of the concept that
      its type names as written, as the condition is*)
    val param_marks =
      map_filter (fn (((a, _), s), (_, Structure (T, _))) =>
          Syntax.structure_mark_of s |> Option.map (fn pos =>
            Proof_Context.structure_var_mark ctxt2 (Binding.name_of a, (T, pos)))
        | _ => NONE) (if_ ~~ ifs) @
      map (Proof_Context.structure_var_mark ctxt2) for_marked;
    (*the structure of an if clause among Ks, the structures in their order*)
    fun structure_of Ks =
      the o AList.lookup (op =) (map (Binding.name_of o #1) structures ~~ Ks) o Binding.name_of;
    val K_of = structure_of Ks;
    val var_names = structure_names @ for_names;
    val _ =
      (case (family, continued) of
        (SOME a, SOME (layer, {name, params = params_P, ...})) =>
          check_parameters a pos D layer name (map (#1 o dest_Free) params_P) var_names
      | _ => ());

    (* types *)

    fun major_only path = is_some (major_walk thy D (map #1 path));
    (*a structure term in an if clause reads as the concept of its head holding of it, by zone
      D's reading of a structure term where a proposition stands (CONCEPT_DESIGN_C_INSTANCE.md
      12)*)
    val raw_conditions =
      ifs |> map (fn (a, Structure (_, (_, C))) =>
          HOLogic.mk_Trueprop (Concept_Package.holds C (K_of a))
        | (_, Stated s) => Syntax.parse_prop ctxt2 s);
    (*the context in which a value is read alone: with the marks on the parameters and in the
      if clauses, which every reading of the declaration sees (marks plan 3.5).  Where the if
      clauses do not read alone, with those on the parameters only.  It reports nothing: the
      last reading reads the same terms again, and reports also what is wrong*)
    val value_ctxt =
      let
        val trial_ctxt = Context_Position.set_visible false ctxt2;
        fun with_marks ts =
          trial_ctxt |> Proof_Context.add_marks (#2 (Syntax.check_terms_marks trial_ctxt ts))
          |> Proof_Context.merge_marks;
        val marked =
          filter (Term.exists_Const (fn (c, _) => c = Proof_Context.implicit_structureN))
            raw_conditions;
      in
        (case try with_marks (param_marks @ marked) of
          SOME ctxt => ctxt
        | NONE => with_marks param_marks)
      end;
    val open_types =
      exists Type_Infer.is_paramT args_D orelse
        exists Concept_Type.has_dummy (map #2 structures @ map (the o #2) for_read);
    val p_D = (args_D, D);
    (*a value for type inference: the term held to its type, which is that of its own concept
      at type arguments of its own where the term is of the type of a concept, and else a
      parameter of type inference; with that concept and that type*)
    fun value t i =
      (case own_concept value_ctxt t i of
        (SOME p, i') =>
          let val T = Concept_Type.value_type thy p
          in ((Type.constraint T t, SOME p, T), i') end
      | (NONE, i') =>
          let val T = Type_Infer.param i' ("'v", \<^sort>\<open>type\<close>)
          in ((Type.constraint T t, NONE, T), i' + 1) end);
    (*The values of the where clauses are read here only where the declaration leaves a type
      open: else the type layer alone reads them.  In a member that continues another, a clause
      whose path walks the major chain only says nothing or is an error: see below*)
    val (clause_values, _) =
      if open_types then
        (clauses |> is_some continued ? filter_out (major_only o #1), length args_D)
        |-> fold_map (fn (path, rhs) => value (Syntax.parse_term ctxt2 rhs) #>> pair path)
      else ([], length args_D);
    (*what must read together, in the order of reading (marks plan 4.1): the type arguments of
      D, held to what is written, and the structures of the if clauses and the for variables,
      which take part as terms; the marks on the parameters, the if clauses, and the values*)
    val base =
      map2 (fn T => Type.constraint (Term.itselfT T) o Logic.mk_type) written_D args_D @
        map (fn x => Free (x, dummyT)) var_names @ param_marks @
        raw_conditions @ map (#1 o #2) clause_values;
    (*What may tell more of the types are links: terms added to the reading, each kept only
      where the declaration still reads with it, in this order.  A link that is dropped leaves
      the fault to the type layer, which reads the clauses again and reports it.
      1. For each where clause, in the order written: its value has the type that its path
         expects; where that does not fit and the value is of a concept further down the
         major chain, the view of the value's own concept has the type expected.
      2. The member that is continued: on the parameters as it takes them, it has the type
         of the view.  The views over a parameter are those from its type as it is inferred
         up to here.  fits: this link is kept.
      3. For the term of others = t, for each field of D that such a structure has at the same
         path: the type of the field is that of what is read of the structure there.  They come
         after the member, whose fields others does not give*)
    fun same_type (T, U) =
      Const (\<^const_name>\<open>Pure.eq\<close>, dummyT) $ Logic.mk_type T $ Logic.mk_type U;
    (*the values are the last terms of base; the context does not reach the proof*)
    val batch_ctxt =
      Value_Reading.invoke (Context.Proof ctxt2)
        ((length base - length clause_values) upto (length base - 1)) ctxt2;
    (*every reading with links but the last is in the context that zone D gives it*)
    val link_ctxt = Link_Reading.invoke (Context.Proof batch_ctxt) () batch_ctxt;
    fun reads links = can (Syntax.check_terms link_ctxt) (base @ links);
    fun keep alternatives kept =
      (case find_first (fn link => reads (kept @ link)) alternatives of
        SOME link => kept @ link
      | NONE => kept);
    val (others_values, path_values) =
      List.partition (fn ([("others", _)], _) => true | _ => false) clause_values;
    fun expected (path, (_, own, V)) =
      let val T = Concept_Type.clause_type thy p_D path in
        if T = dummyT then []
        else
          [same_type (V, T)] ::
            (case (Concept_Type.owner_of_type thy T, own) of
              (SOME (layer, _), SOME p) =>
                (case Concept_Type.part_type thy layer p of
                  SOME U => [[same_type (T, U)]]
                | NONE => [])
            | _ => [])
      end;
    val kept1 = fold (keep o expected) path_values [];
    val member_link =
      continued |> Option.map (fn (layer, {name, ...}: Concept_Type.instance) =>
        let
          val reading = Syntax.check_terms link_ctxt (base @ kept1);
          val xs = take (length var_names) (drop (length args_D) reading);
        in [member_on thy layer p_D name xs] end);
    val fits = (case member_link of SOME link => reads (kept1 @ link) | NONE => true);
    val kept2 = kept1 @ (if fits then these member_link else []);
    val by_paths =
      map #2 others_values |> maps (fn (_, own, T) =>
        (case own of
          SOME _ => map (single o single o same_type) (Concept_Type.others_types thy p_D T)
        | NONE => []));
    (*the marks of the declaration, which hold for all of it (marks plan 3.5, 7.1)*)
    val (checked, marks) = Syntax.check_terms_marks batch_ctxt (base @ fold keep by_paths kept2);
    val (args_D', checked1) = chop (length args_D) checked |>> map Logic.dest_type;
    val p_D' = (args_D', D);
    val ((Ks', for_vars), checked2) =
      chop (length var_names) checked1 |>> chop (length structure_names);
    val if_conditions = take (length ifs) (drop (length param_marks) checked2);
    (*the attributes checked here, before the proof*)
    val conditions = map (apsnd (map (Attrib.check_src ctxt2)) o #1) if_ ~~ if_conditions;
    val params = the_list (Option.map #2 host) @ Ks' @ for_vars;
    (*the list is printed for the context that the command hands on: its marks are outer,
      after the bracket, as in its proof*)
    fun marked_context ctxt =
      ctxt |> Proof_Context.store_marks marks |> Proof_Context.merge_marks
      |> fold Variable.declare_term (params @ map #2 conditions)
      |> fold Variable.declare_typ args_D'
      |> not (null marks) ? Proof_Context.new_marks;
    val context = marked_context ctxt2;
    (*the parameters fixed again as read, without reports: their positions are in this command*)
    fun remake lthy' =
      lthy'
      |> Context_Position.set_visible false
      |> Proof_Context.add_fixes (for_read @ structure_vars) |> #2
      |> Context_Position.restore_visible lthy'
      |> marked_context;

    (* the clauses whose path walks the major chain only, in a family *)

    (*A member that continues another has every view from that view on from it.  A clause
      whose path walks the major chain only gives such a view: read as any term is, at the type
      of that view where it fits, it must be the constant of the view that the path names on the
      parameters of the member, as that constant takes them, up to eta; the clause then says
      nothing.  Else the approved text*)
    val param_names = map (#1 o dest_Free) params;
    fun says_nothing a (layer, {name = c_P, ...}: Concept_Type.instance) view (path, rhs) =
      let
        val own =
          (case Concept_Type.own_layer thy {family = a, concept = view} of
            (_, SOME {member, exact = true, ...}) => SOME member
          | _ => NONE);
        (*both are read at the type of the view, so that a type variable that no parameter fixes
          is the same in both*)
        val T = the (Concept_Type.part_type thy view p_D');
        val check_at = Syntax.check_term context o Type.constraint T;
        val parsed = Syntax.parse_term context rhs;
        val read = check_at parsed handle ERROR _ => Syntax.check_term context parsed;
        val restates =
          (case own of
            SOME c =>
              Envir.aeconv (read,
                check_at (list_comb (Const (c, dummyT), Concept_Type.passed_to thy c params)))
          | NONE => false);
        val xname = member_name a D;
      in
        restates orelse
          error ("Cannot define " ^ quote xname ^ Position.here pos ^ " with " ^
            quote (written_clause (map #1 path) (as_written rhs)) ^ ". The " ^
            Long_Name.base_name layer ^ " part of " ^ quote xname ^ " must be " ^
            quote (space_implode " " (member_name a c_P :: param_names)))
      end;
    (*where the types of the member that is continued do not fit, the type layer reports
      them, and these clauses are not judged*)
    val numbered = map_index I marked_clauses;
    val (numbers, marked_kept) =
      split_list
        (case (family, continued) of
          (SOME a, SOME c) =>
            filter_out (fn (_, (clause as (path, _), _)) =>
              (case major_walk thy D (map #1 path) of
                SOME (view, _) => not fits orelse says_nothing a c view clause
              | NONE => false)) numbered
        | _ => numbered);
    val kept = map #1 marked_kept;
    val member =
      family |> Option.map (fn a =>
        {family = a, continued = continued,
         major_clauses =
          kept |> map_filter (fn (path, rhs) =>
            if major_only path then SOME (map #1 path, as_written rhs) else NONE)});
  in
    {context = context, remake = remake, binding = b', host = host, concept = p_D',
     params = params,
     conditions = conditions,
     wheres = map swap marked_kept, numbers = numbers,
     written =
      {host = Option.map #1 host, concept = p_D',
       if_ =
        (*a structure clause not written in full: its concept at the type as read*)
        map2 (fn (a, Structure (T, p as (_, C))) =>
              K (Binding.name_of a, Structure_Clause
                (if Concept_Type.has_dummy T then Concept_Type.parent_at thy C (structure_of Ks' a)
                 else p))
            | (a, Stated _) => fn prop => (Binding.name_of a, Proposition_Clause prop))
          ifs if_conditions,
       for_ = for_vars},
     clauses = clause_texts, member = member}
  end;


(* the premise table (5.2) *)

(*an entry: the binding of its destruction lemma, as written, and the attributes written on it;
  the premise as it is stated; atom: prop == Trueprop of the formula of HOL that the hidden field
  stores for it*)
type premise = {binding: binding, attributes: Token.src list, prop: term, atom: thm};

fun premise ctxt ((a, atts), prop) : premise =
  {binding = a, attributes = atts, prop = prop, atom = #2 (Concept_Package.atomize ctxt a prop)};

fun formula ({atom, ...}: premise) = HOLogic.dest_Trueprop (Thm.term_of (Thm.rhs_of atom));

(*What an instance gives from concept x, each by the name of its destruction lemma and in the
  order in which the context of the obligation assumes it: for an instance in a concept the
  predicate of the host, by the name ambient, then the conditions in the order written.
  With the host, the theorem conditions ==> host where the conditions entail it, which
  Concept_Fact.host_premise decides (5.2)*)
type premises = {host: (premise * thm option) option, written: premise list};

fun read_premises ({context = ctxt, host, conditions, ...}: reading) : premises =
  let val written = map (premise ctxt) conditions in
    {written = written,
     host = host |> Option.map (fn (C, S) =>
      let
        val ambient =
          premise ctxt
            ((Binding.name "ambient", []), HOLogic.mk_Trueprop (Concept_Package.holds C S));
      in
        (ambient,
          Concept_Fact.host_premise (Proof_Context.theory_of ctxt)
            {host = #prop ambient, conditions = map #prop written})
      end)}
  end;

fun given_of ({host, written}: premises) = the_list (Option.map #1 host) @ written;

(*the table of premises: what the hidden field stores, and so what the equivalence and the
  rule have.  It is without the host where the conditions entail it*)
fun table_of ({host, written}: premises) =
  (case host of SOME (ambient, NONE) => ambient :: written | _ => written);


(* the hidden field *)

(*the equation concept (c ?xs) = ... of an instance, at the instance on its parameters x*)
fun concept_eq_at ctxt x concept_eq =
  let
    val th = Thm.transfer' ctxt concept_eq;
    val lhs = th |> Thm.cprop_of |> Thm.dest_arg |> Thm.dest_arg1 |> Thm.dest_arg;
  in Thm.instantiate (Thm.match (lhs, Thm.cterm_of ctxt x)) th end;

(*concept x from the premises of the table, each as it is stated; eq: concept x = the hidden
  field*)
fun concept_from eq (table: premise list) stated =
  let val formulas = map2 (fn {atom, ...} => Thm.equal_elim atom) table stated in
    @{thm iffD2} OF
      [eq, if null formulas then @{thm TrueI} else foldr1 (uncurry HOLogic.conj_intr) formulas]
  end;

(*each premise of the table with its theorem from concept x, as it is stated*)
fun premises_from eq (table: premise list) concept_x =
  if null table then []
  else
    map2 (fn p as {atom, ...}: premise => fn th => (p, Thm.equal_elim (Thm.symmetric atom) th))
      table (Concept_Package.conjuncts (length table) (@{thm iffD1} OF [eq, concept_x]));

(*each of what an instance gives with its theorem from concept x, as it is stated: the
  premises of the table from the hidden field, and in front of them the predicate of the host
  from the conditions, where they entail it*)
fun given_from ctxt eq (premises as {host, written}: premises) concept_x =
  let val stored = premises_from eq (table_of premises) concept_x in
    (case host of
      SOME (ambient as {prop, ...}, SOME th) =>
        let
          val th' = Thm.transfer' ctxt th;
          val here = Thm.cterm_of ctxt (Logic.list_implies (map #prop written, prop));
        in
          (ambient,
            Drule.implies_elim_list (Thm.instantiate (Thm.match (Thm.cprop_of th', here)) th')
              (map #2 stored)) :: stored
        end
    | _ => stored)
  end;


(*a theorem with those of its premises proved that are among the facts*)
fun discharge_some facts th =
  let
    val found =
      Thm.cprems_of th |> map (fn cp =>
        (cp, find_first (fn fact => Thm.prop_of fact aconv Thm.term_of cp) facts));
  in
    Drule.implies_elim_list th (map (fn (cp, fact) => the_default (Thm.assume cp) fact) found)
    |> Drule.implies_intr_list (map_filter (fn (cp, NONE) => SOME cp | _ => NONE) found)
  end;

(*a theorem with its premises proved from the facts; none where a premise is none of them*)
fun discharge facts th =
  let val th' = discharge_some facts th
  in if Thm.no_prems th' then SOME th' else NONE end;

(*Trueprop (concept t) == Trueprop (concept u), u being t below the views of major parents*)
fun below_views ctxt t =
  Drule.arg_cong_rule \<^cterm>\<open>Trueprop\<close> (Concept_Type.concept_below_views ctxt t);

(*concept u from a theorem Q t for a concept Q, u being t below the views of major parents*)
fun concept_below ctxt th =
  let
    val thy = Proof_Context.theory_of ctxt;
    val base = Concept_Type.base_name thy;
    val (Q, t) = Term.dest_comb (HOLogic.dest_Trueprop (Thm.concl_of th)) |>> dest_Const_name;
    val concept_t =
      if Q = base then th else th RS #entailment (the (Concept_Package.entailment thy Q base));
  in Thm.equal_elim (below_views ctxt t) concept_t end;


(*What the type layer gets an implication concept (c ?xs) ==> concept u from, once the proof
  is finished (step 7): a premise that the instance gives, by its name, or the statement on
  the member that is continued.  prop: the implication on the instance x of the obligation*)
datatype origin = Premise of string | Ancestor;
type implication = {origin: origin, prop: term};

(*The implications of a declaration: one from each premise that the instance gives which
  says a concept of a term, the host of an instance in a concept among them by ambient, whether
  the table has it or not; one from the statement on the member that is continued, ancestor
  being that member on the parameters, where there is such a statement; one of each
  proposition.  u is the term below the views of major parents.  The type layer keeps those
  that give the condition of a source of the instance*)
fun implications thy x (given: premise list) {ancestor} : implication list =
  let
    val base = Concept_Type.base_name thy;
    fun to u =
      Logic.mk_implies
        (apply2 (HOLogic.mk_Trueprop o Concept_Package.holds base)
          (x, Concept_Type.below_major_views thy u));
    fun from_premise ({binding, prop, ...}: premise) =
      (case try HOLogic.dest_Trueprop prop of
        SOME (Const (Q, _) $ u) =>
          if Q = base orelse is_some (Concept_Package.get_concept thy Q)
          then SOME {origin = Premise (Binding.name_of binding), prop = to u} else NONE
      | _ => NONE);
  in
    (map_filter from_premise given @
      the_list (ancestor |> Option.map (fn s => {origin = Ancestor, prop = to s})))
    |> distinct (op aconv o apply2 #prop)
  end;

(*rewrite the arguments of the constant at the head of a term*)
fun args_conv conv ct =
  (case Thm.term_of ct of
    _ $ _ => Conv.combination_conv (args_conv conv) conv ct
  | _ => Conv.all_conv ct);


(* stage one (steps 4 and 6) *)

(*The goal D x is taken apart by its syntax alone: the construction rule of D, the selector
  Simpset once on each premise; then a premise P t for a concept P, t being x under views, is
  taken apart in the same way, down to concept t, which the selector Simpset or the second
  stage closes: concept x is a fact of the context.
  s is the source of x that has the type of x, else V t of the equation x = V t that the type
  layer keeps for this obligation (CONCEPT_DESIGN_C_INSTANCE.md 6.1).  A premise P x on x
  itself is first said of s, where there is one and the selector Simpset closes concept s: by a
  fact of the context, or by a premise of the subgoal.  P s is then a premise on another
  structure, unless the premises of the subgoal have closed it.
  A premise P u on another structure u is left to the second stage where a rule can be used
  on it: a rule one of whose premises is a goal that is being taken apart, from the goal at
  the top down to this premise, cannot be used, nor can one whose depth record is closed (a
  step of the completion behind it gave values with the equations of an instance), nor a rule
  about an arbitrary structure that is not declared safe or is at a concept distance above 0.
  Else it is closed where concept_fact proves it without conditions, and else taken apart.
  A call of the selector Simpset that reaches its bound leaves the subgoal as it is, and the
  subgoal is taken apart as it stands.
  The goal D x at the top, where there is such an s, is closed from D s where concept_fact
  proves D s without conditions, and else taken apart: for an alias of a structure that is
  known to be a D, or an instance whose values are all those of such a structure, the user
  proves nothing again.
  concept_x: concept x, as the context of the obligation has it.
  Declared: x is the instance that is declared.
  On_Continued: for a member that defines no constant, x is the member that it continues, on
  the parameters: a structure that exists, so the goal is closed where concept_fact proves it
  without conditions; else it is taken apart once, and nothing more is done on x*)
datatype role = Declared | On_Continued;

fun stage_one ctxt {concept = D, x, concept_x, role} =
  let
    val thy = Proof_Context.theory_of ctxt;
    val base = Concept_Type.base_name thy;
    val own = (case role of Declared => true | On_Continued => false);
    fun on_x t =
      own andalso
        (t aconv x orelse
          (case Concept_Type.dest_view thy t of SOME s => on_x s | NONE => false));
    (*the axioms are stated on the values of x and of the members of its family; other
      instances are read as the user's simp reads them (8.4)*)
    val values_ctxt =
      let
        val c = dest_Const_name (Term.head_of x);
        val names =
          (case #family (the (Concept_Type.get_instance thy c)) of
            SOME a => map #name (instances_of_family thy a)
          | NONE => [c]);
      in Concept_Type.request_values (Concept_Type.Instances names) ctxt end;
    (*the source of the type of x itself, else the equation x = V t that the type layer keeps
      for this obligation (CONCEPT_DESIGN_C_INSTANCE.md 6.1)*)
    val source =
      if own then
        (case Concept_Type.source_equation ctxt x of
          NONE => Concept_Type.whole_equation ctxt x
        | source => source)
      else NONE;
    (*x = s for that s, under the premise concept s unless the hidden field of s is True: a rule
      of one call of the selector Simpset*)
    val to_source = Option.map (discharge_some [concept_x]) source;
    (*x = s with D s, for that s*)
    val source_statement =
      source |> Option.map (fn eq =>
        (eq, HOLogic.mk_Trueprop (Concept_Package.holds D
          (#2 (HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of eq)))))));
    (*D s ==> D x from x = s, with concept x and concept u closed, u being s below the views of
      major parents, which D s gives*)
    fun from_source eq ds =
      let
        val cds = Thm.cterm_of ctxt ds;
        val head = Thm.cterm_of ctxt (Term.head_of (Concept_Package.holds D x));
      in
        discharge [concept_x, concept_below ctxt (Thm.assume cds)] eq
        |> Option.map (fn xs =>
          Thm.implies_intr cds
            (Thm.equal_elim
              (Thm.symmetric
                (Drule.arg_cong_rule \<^cterm>\<open>Trueprop\<close>
                  (Drule.arg_cong_rule head (mk_meta_eq xs))))
              (Thm.assume cds)))
      end;
    (*the goal proved by concept_fact without conditions*)
    val outright =
      SOLVED'
        (Concept_Fact.concept_fact_tac
          {instantiate = false, conditions = false, max_distance = NONE, warn_goal_limit = true}
          ctxt);
    (*the goal closed by a rule whose premise concept_fact proves without conditions*)
    fun close_by rule = resolve_tac ctxt [rule] THEN' outright;
    (*a subgoal read with its parameters fixed, as concept_fact reads one: the context that
      fixes them, and its conclusion, a proposition, which path keeps and has_applicable_rule
      is asked of*)
    fun focus goal =
      let val ((_, body), ctxt') = Variable.focus NONE goal ctxt
      in (ctxt', Logic.strip_imp_concl body) end;
    (*path: the goals that are being taken apart, from the goal at the top down to this one*)
    fun construct path P i =
      (resolve_tac ctxt [#construction (Concept_Package.the_concept thy P)]
        THEN_ALL_NEW (Concept_Type.selector_simp_tac values_ctxt [] THEN_ALL_NEW continue path)) i
    and continue path i =
      SUBGOAL (fn (goal, _) =>
        (case #2 (focus goal) of
          prop as \<^Const_>\<open>Trueprop for \<open>Const (P, _) $ u\<close>\<close> =>
            if P = base orelse is_none (Concept_Package.get_concept thy P) then all_tac
            else if u aconv x andalso is_some to_source then
              (Concept_Type.selector_simp_tac values_ctxt [the to_source]
                THEN_ALL_NEW after_source path) i
            else if on_x u then construct (prop :: path) P i
            else other path i
        | _ => all_tac)) i
    (*P x after the call with the equation of the source: still on x where concept s was not
      closed, and taken apart; else on another structure*)
    and after_source path i =
      SUBGOAL (fn (goal, _) =>
        (case #2 (focus goal) of
          prop as \<^Const_>\<open>Trueprop for \<open>Const (P, _) $ u\<close>\<close> =>
            if u aconv x then construct (prop :: path) P i else other path i
        | _ => all_tac)) i
    (*P u for another structure u: left where a rule can be used on it; else closed where
      concept_fact proves it without conditions, else taken apart*)
    and other path i =
      SUBGOAL (fn (goal, _) =>
        let val (ctxt', concl) = focus goal in
          (case concl of
            prop as \<^Const_>\<open>Trueprop for \<open>Const (P, _) $ _\<close>\<close> =>
              if Concept_Search.has_applicable_rule ctxt' path prop then all_tac
              else (outright ORELSE' construct (prop :: path) P) i
          | _ => all_tac)
        end) i;
    val dx = HOLogic.mk_Trueprop (Concept_Package.holds D x);
  in
    (case source_statement of
      SOME (eq, ds) =>
        (*the goal at the top closed from D s; else taken apart, D s being a goal under
          construction with D x where no rule can be used on it*)
        (case from_source eq ds of SOME rule => close_by rule 1 | NONE => no_tac)
          ORELSE (fn st =>
            construct
              (if Concept_Search.has_applicable_rule ctxt [dx] ds then [dx] else [dx, ds]) D 1 st)
    | NONE => if own then construct [dx] D 1 else (outright ORELSE' construct [dx] D) 1)
  end;


(* stage two (step 5) *)

(*concept_fact at effective distance 0 on each subgoal that says a concept of a structure: the
  conditions that it leaves come of safe rules alone.  A subgoal that it does not prove stays as
  it is; of one that it proves, the conditions stay that it does not close itself.  The
  subgoals of an obligation have no schematic variables to instantiate*)
fun stage_two ctxt =
  let
    val thy = Proof_Context.theory_of ctxt;
    val base = Concept_Type.base_name thy;
    fun concept_goal goal =
      (case Logic.strip_assums_concl goal of
        \<^Const_>\<open>Trueprop for \<open>Const (P, _) $ _\<close>\<close> =>
          P = base orelse is_some (Concept_Package.get_concept thy P)
      | _ => false);
  in
    ALLGOALS (SUBGOAL (fn (goal, i) =>
      if concept_goal goal then
        TRY
          (Concept_Fact.concept_fact_tac
            {instantiate = false, conditions = true, max_distance = SOME 0,
             warn_goal_limit = true}
            ctxt i)
      else all_tac))
  end;


(* what the finished proof gives (step 7) *)

(*The approved texts at the end of a declaration (CONCEPT_DESIGN_C_INSTANCE.md 16.2): what is
  defined, then the fact on the name of the instance.  A declaration whose values gave
  equalities prints the first part at the end of concept_instance, with the line that asks for
  satisfies_concept_axioms, and the second at the end of that command*)

(*the constant*)
fun pretty_defined thy c =
  [Pretty.str "Defined the new constant", Concept_Package.pretty_constant thy c];

(*for a member that defines no constant: the member of the concept D in the family, on the
  member that it continues, by its constant*)
fun pretty_no_constant thy {family = a, concept = D, continued = c_P} =
  let val {concept = (_, P), ...} = the (Concept_Type.get_instance thy c_P) in
    [Pretty.str
      ("Defined no new constant: " ^ Long_Name.base_name D ^ " shares the type of " ^
        Long_Name.base_name P ^ ", so the existing " ^ member_name a c_P ^ " is used")]
  end;

(*the fact, by the name of the instance as it is shown*)
fun pretty_proved thy shown fact =
  [Pretty.str "Proved the concept fact",
   Pretty.block
    [Pretty.str "  ", Pretty.str (shown ^ ":"), Pretty.brk 1,
     Thm.pretty_thm (Proof_Context.init_global thy) fact]];

(*the line after what is defined, where the rest of the obligation waits*)
fun pretty_waiting shown =
  [Pretty.str
    ("Please prove the concept fact of " ^ quote shown ^ " with satisfies_concept_axioms")];

fun write_result thy prts =
  if Config.get_global thy Proof_Display.show_results then Pretty.writeln (Pretty.chunks prts)
  else ();

(*the binding a of a fact, under the binding b of the instance, where a is written*)
fun fact_binding b a =
  Binding.new_pos (Binding.pos_of a) (Binding.qualify_name true b (Binding.name_of a));

(*Facts with what their attributes declare.  They are bound in the theory, not through the
  target of a host; at every level of a block they are declared too, without a name, so that
  the rest of the block has what they declare, as it has for any fact of Isabelle*)
fun note_facts facts lthy =
  let
    val (stored, lthy') =
      lthy |> Local_Theory.raw_theory_result (Global_Theory.note_thmss "" facts);
    val declared = map (apfst (apfst (K Binding.empty))) facts;
  in
    (stored,
      lthy' |> Local_Theory.map_contexts (K (Proof_Context.note_thmss "" declared #> #2)))
  end;

(*a declaration in the theory and at every level of a block*)
fun declare_everywhere declaration =
  Local_Theory.raw_theory (Context.theory_map declaration) #>
  Local_Theory.map_contexts (K (Context.proof_map declaration));

(*Facts of the context of the obligation as they leave for the theory, after their attributes
  have been evaluated there (Concept_Package.evaluate): the theorems have left already; the
  attributes that are left go with them, their arguments by the morphism to the theory, a fact
  among them by the rule for existing facts with the assumption of the block, else by leave.
  They act on the global form as it is stored, with its name, the same at the theory and at
  every level of a block*)
fun store_evaluated {context, assumption, leave} facts lthy =
  let
    val thy = Proof_Context.theory_of lthy;
    val ctxt = Proof_Context.transfer thy context;
    val thy_ctxt = Proof_Context.init_global thy;
    val to_theory = Proof_Context.export_morphism ctxt thy_ctxt;
    val global =
      Concept_Package.Global_Facts.transform
        (Concept_Package.Global_Facts.leaving assumption
          {export =
            Morphism.morphism "Concept_Instance.store_evaluated"
             {binding = [], typ = [K (Morphism.typ to_theory)],
              term = [K (Morphism.term to_theory)], fact = [K (map leave)]},
           as_it_is = Variable.export_morphism ctxt thy_ctxt}
         |> Morphism.set_context thy)
        facts;
    val (stored, lthy') =
      lthy |> Local_Theory.raw_theory_result (Concept_Package.Global_Facts.store "" global);
    val declared =
      Concept_Package.Global_Facts.transform Morphism.identity
        (Concept_Package.as_stored (Concept_Package.Global_Facts.dest global) stored);
  in
    (stored,
      lthy' |> Local_Theory.map_contexts (K (Concept_Package.Global_Facts.declare "" declared)))
  end;

(*An equation of rewrites as it is stored, but for its premise: the arguments of the constant
  at the head of its left side are rewritten by the selector Simpset of ctxt, the context of the
  obligation, where concept t is a fact.  There the equation meets what simp makes of a term.
  The equation is of either kind, = or ==, as Concept_Reasoner.left_side reads it.  The
  rewriting may use any fact of that context, so the equation comes back under the assumptions
  of the context*)
fun stored_equation ctxt =
  let
    val left = Conv.arg1_conv (args_conv (Concept_Type.selector_conv ctxt));
    fun equation ct =
      (case Thm.term_of ct of
        Const (\<^const_name>\<open>Pure.eq\<close>, _) $ _ $ _ => left ct
      | _ => HOLogic.Trueprop_conv left ct);
  in Conv.fconv_rule (Conv.try_conv (Conv.concl_conv ~1 equation)) end;

(*the name of the part that a left side under views of major parents is, in the texts on it:
  the owner concept of its type*)
fun part_name thy lhs =
  Long_Name.base_name (#1 (the (Concept_Type.owner_of_type thy (fastype_of lhs))));

(*The approved error where the left side lhs of an equation of rewrites is, under views of major
  parents, a variable (a parameter, the ambient structure, a variable of the equation) or a term
  with a variable at its head (Concept_Reasoner.variable_below_views): the equation would
  rewrite that part of every structure of its type, and the table could keep no rule for it
  (CONCEPT_DESIGN_C_INSTANCE.md 8.2).  shown: the equation, quoted with its position.  Its
  schematic variables print as written*)
fun check_variable_left_side ctxt shown lhs =
  let val thy = Proof_Context.theory_of ctxt in
    (case Concept_Reasoner.variable_below_views thy lhs of
      NONE => ()
    | SOME u =>
        let
          val ctxt' = Config.put show_question_marks false ctxt;
          val str = Syntax.string_of_term ctxt';
          val what =
            if is_Var u orelse is_Free u then
              "the variable " ^ quote (str u) ^ " as its left side, since it would rewrite that" ^
                " of every " ^ quote (Syntax.string_of_typ ctxt' (fastype_of u))
            else
              quote (str u) ^ " as its left side, as " ^ quote (str (Term.head_of u)) ^
                " is a variable";
        in
          error ("The rewriting " ^ shown ^ " cannot have the " ^ part_name thy lhs ^ " part of " ^
            what ^ "\nPlease state it as a simp lemma instead")
        end)
  end;

(*The equations of rewrites that are kept, as they are stored: each by its own name, as a
  rewrite rule of simp; all of them by the name rewrites; and, through the reasoner, in the
  selector Simpset, with the entries of the theory completed by them and by the equations that
  the type layer gives for the instance, as one declaration; the reasoner is called also where
  there are no rewrites.
  The attributes of an equation, the user's and then simp, are evaluated once in the context of
  the obligation, on the equation as it is proved there (CONCEPT_DESIGN_A_DECLARATION.md 7.5):
  those that change it act on it.  Then it is stored (stored_equation) and leaves for the
  theory, with the attributes that are left (store_evaluated).
  What the attributes leave is refused after the proof where it is no equation, and where its
  left side, as it is stored, is a part of a variable, as one so written is when it is read
  (check_variable_left_side).
  declaration: the instance, which declares them; bindings: of each equation, with the equation
  as it is written; coming_premises: the premises that leave puts in front of them, concept t of
  their instance or none (Concept_Package.put_coming_premises).
  context: that of the obligation; premise: D t, by which each of
  proved, D t ==> the equation, is the equation; assumption: that of the block, for a nested
  instance; leave: how a result just proved leaves for the theory, never as a fact that exists
  already: each equation, and a fact among the arguments that the rule for existing facts does
  not take*)
fun note_rewrites b {declaration, bindings: (Attrib.binding * string) list, coming_premises}
    {context, premise, proved, assumption, leave} lthy =
  let
    val (rules, lthy') =
      if null bindings then ([], lthy)
      else
        let
          val thy = Proof_Context.theory_of lthy;
          (*with what the declaration gives before the equations*)
          val ctxt = Proof_Context.transfer thy context;
          val simp = Attrib.internal \<^here> (K Simplifier.simp_add);
          val groups =
            Concept_Package.evaluate (Concept_Package.put_coming_premises coming_premises ctxt)
              (map2 (fn ((a, atts), _) => fn th =>
                ((if Binding.is_empty a then a else fact_binding b a, atts @ [simp]),
                  [([Thm.implies_elim th premise], [])])) bindings proved);
          (*each theorem with how it is stored*)
          val groups' = map (Attrib.map_thms (fn th => (th, stored_equation ctxt th))) groups;
          (*a theorem in quotes, its variables renumbered, as an attribute may have raised them*)
          val shown =
            quote o Syntax.string_of_term (Config.put show_question_marks false ctxt) o
              Thm.prop_of o Drule.zero_var_indexes;
          (*th: what the attributes atts of the equation written s leave of it, stored as
            stored0*)
          fun check_result ((_, atts), s) (th, stored0) =
            let val stored = Drule.zero_var_indexes stored0 in
              (case try Concept_Reasoner.left_side stored of
                SOME lhs =>
                  check_variable_left_side ctxt
                    (shown stored ^ Position.here (Input.pos_of (Syntax.read_input s))) lhs
              | NONE =>
                  let
                    val (attributes, turn, culprit) =
                      (case atts of
                        [_] => ("attribute", "turns", "it")
                      | _ => ("attributes", "turn", "the attribute that does so"));
                  in
                    error ("The " ^ attributes ^ " of the rewriting " ^ quoted s ^ " " ^ turn ^
                      " it into " ^ shown th ^ ", which is not an equation\nPlease remove " ^
                      culprit)
                  end)
            end;
          val _ =
            (bindings ~~ groups') |> List.app (fn (binding, group) =>
              List.app (check_result binding) (maps #1 (#2 (List.last group))));
          (*The equations leave first, with no hyps and no fixed variables, so that the morphism
            moves the arguments alone.  A fact among them that the rule for existing facts does
            not take, one under a condition of the instance, leaves as the equations do*)
          val (stored, lthy1) =
            lthy |> store_evaluated {context = ctxt, assumption = assumption, leave = leave}
              (Attrib.map_thms (leave o #2) (flat groups'));
          (*of each equation, the entry with its name; before it, any that evaluation split off*)
          val rules = maps (#2 o List.last) (unflat groups stored);
        in
          (rules,
           lthy1
           |> note_facts [((Binding.qualify_name true b "rewrites", []), [(rules, [])])]
           |> #2)
        end;
  in
    lthy'
    |> declare_everywhere
        (Concept_Reasoner.add_instance_equations
          {declaration = declaration, conditioned = not (null coming_premises), rewrites = rules,
           pos = Binding.pos_of b})
  end;

(*An instance whose constant is defined, with what its obligation is stated from (steps 2 and
  3).  binding: the name of the instance, under that of the host; x: the instance on its
  parameters; conditional: the declaration has an if clause; eq: concept x = the hidden field;
  concept_x: concept x from the premises of the table, which the context of the obligation
  assumes; bindings: the name and the attributes of each equation of rewrites that is kept, with
  the equation as it is written; implications: what the type layer gets once the proof is
  finished; written: the declaration as it is written; defined: what is printed of the
  definition before the fact, nothing where concept_instance has printed it*)
type obligation =
 {binding: binding, concept: string, instance: Concept_Type.instance, x: term,
  premises: premises, conditional: bool, eq: thm, concept_x: thm,
  bindings: (Attrib.binding * string) list, implications: implication list,
  written: written, defined: Pretty.T list};

(*the host of an instance in a concept: the concept of the conclusion of its destruction lemma
  ambient*)
fun host_concept thy x =
  Concept_Package.ambient_of thy x
  |> Option.map (dest_Const_name o Term.head_of o HOLogic.dest_Trueprop o Thm.concl_of);

(*leading: D x, or the two A ==> D x and A where the declaration states of the member that is
  continued that its concept holds of it; proved_equations: for each equation of rewrites
  that is kept, D x ==> the equation; all in the context of the obligation*)
fun finish lthy
    ({binding = b, concept = D, instance = {name = c, ...}, x, premises, conditional, eq,
      concept_x, bindings, implications, written, defined}: obligation)
    (leading, proved_equations) ctxt =
  let
    val (dx, ancestor_holds) =
      (case leading of
        [th, a] => (Thm.implies_elim th a, SOME a)
      | _ => (the_single leading, NONE));
    val thy = Proof_Context.theory_of ctxt;
    val base = Concept_Type.base_name thy;
    val cert = Thm.cterm_of ctxt o HOLogic.mk_Trueprop;
    val export = Goal.norm_result ctxt #> Drule.export_without_context;
    fun to_concept C = #entailment (the (Concept_Package.entailment thy C base));

    (* the destruction lemmas and of_concept *)

    val cx = Thm.assume (cert (Concept_Package.holds base x));
    val from_concept = Thm.implies_intr (Thm.cprop_of cx);
    val table = table_of premises;
    (*each of what the instance gives with its theorem from concept x: the destruction lemmas,
      ambient first where there is a host*)
    val given = given_from ctxt eq premises cx;
    (*the package's own, before the attributes written on the if clauses*)
    val destructions =
      map (fn ({binding, ...}: premise, th) => (binding, export (from_concept th))) given;
    (*what is proved under the assumptions of the context, which are what the instance gives,
      holds under concept x in their place*)
    val given_props = map (Thm.cterm_of ctxt o #prop o #1) given;
    fun under_concept th =
      Drule.implies_elim_list (Drule.implies_intr_list given_props th) (map #2 given);
    val dx_from_concept = under_concept dx;
    val of_concept_x = from_concept dx_from_concept;

    (* the rule from the premises of the table, and the equivalence with their conjunction *)

    val rule =
      Thm.implies_elim of_concept_x concept_x
      |> fold_rev (Thm.implies_intr o Thm.cterm_of ctxt o #prop) table;
    fun iff () =
      let
        val dx' = Thm.assume (cert (Concept_Package.holds D x));
        val holds_iff_concept =
          Drule.implies_elim_list
            (Drule.infer_instantiate' ctxt (map (SOME o Thm.dest_arg o Thm.cprop_of) [dx', cx])
              @{thm iffI})
            [Thm.implies_intr (Thm.cprop_of dx') (dx' RS to_concept D), of_concept_x];
      in @{thm trans} OF [holds_iff_concept, eq] end;
    (*on the name of the instance: its fact where the table is empty, else the equivalence*)
    val fact = export (if null table then rule else iff ());

    (*each implication concept (c ?xs) ==> concept u, from what gives it*)
    val handed =
      implications |> map (fn {origin, ...} =>
        export (from_concept (concept_below ctxt
          (case origin of
            Premise a =>
              #2 (the (find_first (fn ({binding, ...}: premise, _) => Binding.name_of binding = a)
                given))
          | Ancestor => under_concept (the ancestor_holds)))));

    (*an equation of rewrites, or a condition given as an argument of its attributes, as it leaves
      for the theory: under the premise concept (c ?xs), which is not there for an instance whose
      hidden field is True.  Whatever assumption of the context the rewriting of its left side or
      an attribute has used, concept x stands in its place*)
    fun leave th =
      let val th' = from_concept (under_concept th)
      in export (if null table then Thm.implies_elim th' concept_x else th') end;

    val intro = if conditional then Classical.unsafe_intro NONE else Classical.safe_intro NONE;
    (*the destruction lemmas as they are bound: the attributes written on an if clause are
      evaluated once in the context of the obligation, on the condition as it is assumed there,
      and what they leave of it holds under concept x (CONCEPT_DESIGN_C_INSTANCE.md 7.5)*)
    val assumption = Option.map (Thm.cterm_of ctxt o #prop o #1) (#host premises);
    val groups =
      Concept_Package.evaluate (Concept_Package.put_coming_premises [Thm.cprop_of cx] ctxt)
        (map2 (fn ({binding, attributes, ...}: premise, _) => fn A =>
            ((fact_binding b binding, attributes), [([Thm.assume A], [])]))
          given given_props);
    val (stored, lthy0) =
      lthy |> store_evaluated {context = ctxt, assumption = assumption, leave = leave}
        (Attrib.map_thms (export o from_concept o under_concept) (flat groups));
    (*what is bound under its name where the attributes left the lemma as it was, else the lemma
      with that name hint; before it, any entry that evaluation split off*)
    val destructions' =
      map2 (fn (_, th) => fn group =>
          let val th' = the_single (#2 (List.last group))
          in if Thm.eq_thm_prop (th, th') then th' else Concept_Package.save_hint th' th end)
        destructions (unflat groups stored);
    val (of_concept, lthy1) =
      lthy0
      |> note_facts
        [((fact_binding b (Binding.name "of_concept"), []), [([export of_concept_x], [])])]
      |>> (the_single o #2 o the_single);
    (*the rule as it is noted, with its name where it has one, which the intro table records*)
    val (noted_rule, lthy2) =
      lthy1
      |> Local_Theory.raw_theory (fn thy =>
          thy
          |> Concept_Package.add_instance_facts c
              {destructions = map (Binding.name_of o #1) destructions ~~ destructions',
               of_concept = of_concept}
          |> fold (Concept_Type.add_implication c) handed)
      |> note_facts
          (if null table then [((b, []), [([fact], [intro])])]
           else
            [((b, []), [([fact], [])]),
             (*the rule has no name*)
             ((Binding.empty, []), [([export rule], [intro])])])
      |>> (the_single o #2 o List.last);
    val lthy' =
      lthy2
      |> note_rewrites b
          {declaration = Concept_Reasoner.Instance c, bindings = bindings,
           coming_premises = if null table then [] else [Thm.cprop_of cx]}
          {context = ctxt, premise = dx, proved = proved_equations,
           assumption = assumption, leave = leave}
      (*the rule goes into the intro table, and the fact is activated*)
      |> declared noted_rule written
          {name = c, binding = b, theorem = of_concept, has_rewrites = not (null bindings)};
    val thy' = Proof_Context.theory_of lthy';
    val _ =
      write_result thy' (defined @ pretty_proved thy' (Proof_Context.extern_const lthy' c) fact);
  in lthy' end;

(*A member that defines no constant (5.6), with what its obligation is stated from.  binding:
  its name, by its family and its concept; assumed: concept s, for the member s that it
  continues on the parameters, as the context of the obligation assumes it; none where the
  hidden field of s is True; bindings, written, defined: as for an instance whose constant is
  defined*)
type member_obligation =
 {binding: binding, family: string, concept: string, assumed: thm option,
  bindings: (Attrib.binding * string) list, written: written, defined: Pretty.T list};

(*leading: D s; proved_equations: for each equation of rewrites that is kept, D s ==> the
  equation; in the context of the obligation.  The fact, under the premise concept s where
  that is assumed, is bound by the name of the member; of_concept and destruction lemmas
  there are none*)
fun finish_member lthy
    ({binding = b, family, concept = D, assumed, bindings, written, defined}: member_obligation)
    (leading, proved_equations) ctxt =
  let
    val ds = the_single leading;
    val export = Goal.norm_result ctxt #> Drule.export_without_context;
    val from_concept =
      (case assumed of
        SOME concept_s => Thm.implies_intr (Thm.cprop_of concept_s)
      | NONE => I);
    val fact = export (from_concept ds);
    (*an equation of rewrites as it leaves for the theory, under the premise concept s where
      that is assumed*)
    val leave = export o from_concept;
    val name = member_name family D;
    (*the fact as it is noted, with the name that the intro table records*)
    val (noted_fact, lthy1) =
      lthy
      |> note_facts [((b, []), [([fact], [Classical.safe_intro NONE])])]
      |>> (the_single o #2 o the_single);
    val lthy' =
      lthy1
      |> note_rewrites b
          {declaration = Concept_Reasoner.Instance name, bindings = bindings,
           coming_premises = map Thm.cprop_of (the_list assumed)}
          {context = ctxt, premise = ds, proved = proved_equations, assumption = NONE,
           leave = leave}
      (*the fact is the rule of the member, and it is what is activated*)
      |> declared noted_fact written
          {name = name, binding = b, theorem = fact, has_rewrites = not (null bindings)};
    val thy' = Proof_Context.theory_of lthy';
    val _ =
      write_result thy' (defined @ pretty_proved thy' name fact);
  in lthy' end;


(* the command *)

(*a member of a family is entered into the type layer's table*)
fun enter_member ({concept = (_, D), binding = b, member, ...}: reading) head =
  (case member of
    SOME {family = a, major_clauses, ...} =>
      Concept_Type.add_member
        {family = a, concept = D, head = head, pos = Binding.pos_of b,
         major_clauses = major_clauses}
  | NONE => I);

(*the approved text where premises of the equation s of rewrites, read as prop, have concept
  facts inside a conjunction (5.2): a warning, an error in strict mode*)
fun check_conjoined ctxt s prop =
  (case
    distinct (op aconv)
      (maps (Concept_Package.conjoined_concept_facts ctxt) (Logic.strip_imp_prems prop))
   of
    [] => ()
  | facts =>
      let
        val strict = Config.get ctxt Concept_Package.strict_mode;
        val (noun, pronoun) =
          (case facts of [_] => ("concept fact", "it") | _ => ("concept facts", "each"));
      in
        (if strict then error else warning)
          ("The rewriting " ^ quoted s ^ (if strict then " cannot" else " should not") ^
            " have the " ^ noun ^ " " ^
            Concept_Type.commas_and (map (quote o Syntax.string_of_term ctxt) facts) ^
            " inside a conjunction. Please write " ^ pronoun ^ " as a premise of its own")
      end);

(*Where an equation of the type layer comes from: the second line of the approved text of a
  conflict (CONCEPT_DESIGN_C_INSTANCE.md 16.7).  own: the constant being declared, with its where
  clauses by their positions; none for a member that defines no constant*)
fun existing_origin ctxt own origin =
  let
    val consts = Sign.const_space (Proof_Context.theory_of ctxt);
    fun here c = Position.here (Name_Space.the_entry_pos consts c);
    fun instance c = "the instance " ^ quote (extern_instance ctxt c) ^ here c;
  in
    (case (origin, own) of
      (Concept_Type.Comes_From_Clause (c, pos), SOME (c', clauses)) =>
        if c = c' then the (AList.lookup (op =) clauses pos) ^ Position.here pos else instance c
    | (Concept_Type.Comes_From_Clause (c, _), NONE) => instance c
    | (Concept_Type.Comes_From_Instance c, _) => instance c
    | (Concept_Type.Comes_From_Concept C, _) =>
        "the concept " ^ quote (Long_Name.base_name C) ^ here C)
  end;

(*The approved error where the type layer rewrites left, the left side of the equation s of
  rewrites as it is stored, at its head, to a term whose selector-normalized form is not right,
  that of the right side, up to eta (CONCEPT_DESIGN_C_INSTANCE.md 8.2, 16.7); form makes the
  selector-normalized form in the context judging.  The premises of the equation of the type
  layer do not count: judging may not close them*)
fun check_conflict ctxt own judging form s (left, right) =
  (case Concept_Type.rewrite_at_head judging left of
    SOME (th, origin) =>
      let
        (*u: the head of left applied to its first arguments*)
        val (u, r) = Logic.dest_equals (Thm.concl_of th);
        val existing = form (betapplys (r, drop (length (Term.args_of u)) (Term.args_of left)));
      in
        if Envir.aeconv (existing, right) then ()
        else
          error ("The rewriting " ^ quoted s ^ " conflicts with the existing rewriting " ^
            quote (Syntax.string_of_term ctxt (HOLogic.mk_eq (left, existing))) ^
            "\nThe existing rewriting comes from " ^ existing_origin ctxt own origin)
      end
  | NONE => ());

(*The context of the obligation on the instance t: the constant at the head of t, below views of
  major parents, is read at the type that it has in t.  Else, on an instance with a type
  variable that no parameter has, what is written there (an equation of rewrites, an argument
  of its attributes, the proof) would speak of another type than the premise*)
fun constrain_instance t ctxt =
  let
    val (c, T) =
      dest_Const (Term.head_of (Concept_Type.below_major_views (Proof_Context.theory_of ctxt) t));
  in Proof_Context.add_const_constraint (c, SOME T) ctxt end;

(*The equations of rewrites that are kept (step 3), read in the context of the obligation, with
  the names of their attributes checked there, each as it is written too.  One that is not an
  equation under premises is refused, and so is one whose left side is a part of a variable
  (check_variable_left_side).  Each is judged on its whole left side as it is stored, in the
  context judging (CONCEPT_DESIGN_C_INSTANCE.md 8.2): redundant where the selector Simpset brings
  its two sides to the same term up to eta, the approved warning, and the equation is left out;
  else refused where it conflicts with the type layer (check_conflict); else kept.  own: as
  existing_origin takes it*)
fun read_rewrites ctxt own judging rewrites =
  let
    fun rewritten conv = Thm.term_of o Thm.rhs_of o conv o Thm.cterm_of judging;
    val form = rewritten (Concept_Type.selector_conv judging);
    val normal = rewritten (args_conv (Concept_Type.selector_conv judging));
  in
    rewrites |> map_filter (fn ((a, atts), s) =>
      let
        val binding = (a, map (Attrib.check_src ctxt) atts);
        val prop = Syntax.read_prop ctxt s;
        val (lhs, rhs) =
          (case try (HOLogic.dest_eq o HOLogic.dest_Trueprop o Logic.strip_imp_concl) prop of
            SOME sides => sides
          | NONE =>
              error ("The rewriting " ^ quoted s ^ " must have the form \"left = right\" or " ^
                "\"premises \<Longrightarrow> left = right\""));
        (*as it is stored: the arguments of its head rewritten*)
        val left = normal lhs;
        val _ = check_variable_left_side ctxt (quoted s) left;
        val _ = check_conjoined ctxt s prop;
        val right = form rhs;
      in
        if Envir.aeconv (form left, right) then
          (warning ("The rewriting " ^ quoted s ^ " is redundant and thus ignored"); NONE)
        else
          (check_conflict ctxt own judging form s (left, right);
           SOME ((binding, s), prop))
      end)
  end;

(*The statements of an obligation and what the user gets of them (steps 3 to 6): the leading
  propositions, then for each equation of rewrites that is kept, dt ==> the equation; the
  conjunction is taken apart, and stage one is run on the first of them and stage two on all.
  Equal subgoals are left once, before stage two so that it runs once on each, and after it,
  as the conditions that it leaves can repeat a subgoal.  Before the last, each subgoal drops its
  premises True and its bound variables that occur nowhere, and is closed when it has become
  True (a premise False makes it so); subgoals that differ only so are then left once too.
  finished: what the finished proof gives,
  of the theorems of the leading propositions and those of the equations*)
fun state_obligation {leading, dt, equations, stage} finished ctxt =
  ctxt
  |> Proof.theorem NONE (fn proved => finished (chop (length leading) (flat proved)))
      (map (fn prop => [(prop, [])]) leading @
        map (fn prop => [(Logic.mk_implies (dt, prop), [])]) equations)
  |> Proof.refine_singleton
      (Method.Basic (fn ctxt' => fn _ =>
        CONTEXT_TACTIC
          (Goal.conjunction_tac 1 THEN stage_one ctxt' stage THEN distinct_subgoals_tac THEN
            stage_two ctxt' THEN
            ALLGOALS (fn i =>
              CONVERSION (Concept_Type.meta_true_conv ctxt') i THEN
              TRY (resolve_tac ctxt' [@{thm TrueI}] i)) THEN
            distinct_subgoals_tac)));

(*the assumptions of an obligation, as assume makes them in a proof: they are found by their
  propositions too.  They are the command's own, so they are taken apart whatever
  auto_concept_extraction says, as the assumption of the block of a concept is*)
fun assume_all assms ctxt =
  ctxt
  |> Config.put Concept_Package.auto_extraction true
  |> Proof_Context.set_stmt true
  |> Proof_Context.add_assms Assumption.assume_export assms
  ||> Proof_Context.restore_stmt ctxt
  ||> Config.restore Concept_Package.auto_extraction ctxt;

(*The names of the equations of the fields of instance x, bound under b, the binding of x: one
  for each field that the type layer names, by its path, declared at the clause that gives its
  value (CONCEPT_DESIGN_C_INSTANCE.md 6.4).  A name is a dynamic fact: its equation is made
  here, once, and kept without its theory; it is in no simpset*)
fun name_fields b x thy =
  fold (fn {field, path, pos, ...}: Concept_Type.named_field =>
      let
        val eq = Thm.trim_context (Concept_Type.field_equation thy x field);
        val binding =
          Binding.new_pos pos (fold (fn seg => fn b' => Binding.qualify_name true b' seg) path b);
      in Global_Theory.add_thms_dynamic (binding, fn context => [Thm.transfer'' context eq]) end)
    (Concept_Type.named_fields thy x) thy;

(*a declaration that defines no constant: of a refinement, in a family, without a condition.
  Such a member continues the member of its own type*)
fun defines_none thy ({concept = (_, D), conditions, member, ...}: reading) =
  is_some member andalso null conditions andalso refinement thy D;

(* declarations that wait for satisfies_concept_axioms (CONCEPT_DESIGN_C_INSTANCE.md 2.1) *)

(*A declaration whose values gave equalities, which the user has proved, its constant defined:
  state stating the rest of its obligation in the local theory of satisfies_concept_axioms.  With
  its name, as Declarations will have it, and the place of the declaration, the concept of its
  block or none for the theory.  The most recent first; none at the beginning of each theory*)
type waiting = {name: string, place: string option, state: local_theory -> Proof.state};

structure Waiting = Theory_Data
(
  type T = waiting list;
  val empty = [];
  fun merge _ = [];
);

val _ =
  Theory.setup (Theory.at_begin (fn thy =>
    if null (Waiting.get thy) then NONE else SOME (Waiting.put [] thy)));

(*What a declaration gives once its constant is defined.  name: that of the instance, as
  Declarations will have it; defined: what is printed of the definition; now: what states the
  rest of the obligation in the local theory of the definition; later: the same in a local
  theory of a later command, which makes its context again*)
type defining = {name: string, defined: Pretty.T list, now: local_theory -> Proof.state,
  later: local_theory -> Proof.state};

(*what an equality is about, for each of its fields: the path of the field; what assigned the
  value stored, a clause by its number among the clauses as written, the term after = first, or
  the member continued; the clause of the other value; the routes of the two values where one
  clause gives both (CONCEPT_DESIGN_C_INSTANCE.md 15)*)
datatype assigned = Clause of int | Member of string;
type about = {path: string list, stored: assigned, given: int, routes: (string * string) option};

(*put on the context of the goal of the equalities as stated; the contexts of its proof inherit
  it*)
structure Equalities_About = Proof_Data(type T = about list list fun init _ = []);
val equalities_of = Equalities_About.get;

(*of the equalities of the type layer, for a reading*)
fun about_of ({numbers, member, ...}: reading) (equalities: Concept_Type.equality list) =
  equalities |> map (#about #> map (fn {path, stored, given} =>
    let
      val (assigned, routes) =
        (case stored of
          SOME {clause, route} =>
            (Clause (nth numbers clause),
              if clause = #clause given
              then SOME (apply2 (space_implode ".") (route, #route given)) else NONE)
        | NONE =>
            let val {family, continued, ...} = the member
            in (Member (member_name family (#name (#2 (the continued)))), NONE) end);
    in {path = path, stored = assigned, given = nth numbers (#clause given), routes = routes} end));

(*The obligation of a declaration, from the equalities of the values that were not found the
  same, which are stated in ctxt with what they are about; define defines the constant from
  their theorems.  Without equalities the rest is stated at once; else the equalities are, and
  at the end of their proof the rest waits for satisfies_concept_axioms*)
fun obligation_of place reading (equalities: Concept_Type.equality list) ctxt
    (define: thm list -> local_theory -> defining * local_theory) lthy =
  if null equalities then
    let val ({now, ...}, lthy') = define [] lthy in now lthy' end
  else
    ctxt
    |> Equalities_About.put (about_of reading equalities)
    |> Proof.theorem NONE (fn proved => fn _ =>
        let
          val ({name, defined, later, ...}, lthy') = define (flat proved) lthy;
          val _ =
            write_result (Proof_Context.theory_of lthy')
              (defined @ pretty_waiting (extern_instance lthy' name));
          val waiting = {name = name, place = place, state = later};
        in lthy' |> Local_Theory.raw_theory (Waiting.map (cons waiting)) end)
      (map (fn {prop, ...} => [(prop, [])]) equalities);

fun place_here lthy = Option.map #1 (host_of "satisfies_concept_axioms" lthy);

(*the declarations that wait for satisfies_concept_axioms where it would stand next, in the
  context outside a proof as Toplevel.generic_theory_of gives it, the most recent first; by the
  names Declarations has for them once done: the constant, or a.D for a member that defines
  none; none where concept_instance cannot stand*)
fun waiting_here context =
  let val lthy = Context.cases Named_Target.theory_init I context in
    (case try place_here lthy of
      SOME place =>
        map #name (filter (fn w => #place w = place) (Waiting.get (Proof_Context.theory_of lthy)))
    | NONE => [])
  end;

(*satisfies_concept_axioms: the obligation of the most recent declaration of this theory and this
  place that still waits for it*)
fun axioms_cmd lthy =
  let
    val place = place_here lthy;
    val waiting = Waiting.get (Proof_Context.theory_of lthy);
  in
    (case find_index (fn w => #place w = place) waiting of
      ~1 => error "No concept_instance here is waiting for satisfies_concept_axioms"
    | i =>
        lthy
        |> Local_Theory.raw_theory (Waiting.put (nth_drop i waiting))
        |> #state (nth waiting i))
  end;

val _ =
  Outer_Syntax.local_theory_to_proof \<^command_keyword>\<open>satisfies_concept_axioms\<close>
    "prove the concept fact of the last instance declared here whose values gave equalities"
    (Scan.succeed axioms_cmd);

fun member_cmd rewrites
    (reading as {context, remake, binding = b', concept as (_, D), params, wheres, written,
      member, ...}: reading) lthy =
  let
    val thy = Proof_Context.theory_of lthy;
    val base = Concept_Type.base_name thy;
    val {family = a, continued, ...} = the member;
    val (layer, {name = c_P, ...}: Concept_Type.instance) = the continued;

    (* the context of the obligation (step 3): under concept s, unless the hidden field of s is
      True; nothing where the member does not fit, which the type layer reports.  s: the member
      on the parameters as it takes them, the term that the type layer gives back below, as the
      member continued has the type of the layer *)

    fun obligation_context ctxt =
      (case
        try (Syntax.check_term ctxt)
          (member_on (Proof_Context.theory_of ctxt) layer concept c_P params)
       of
        SOME s =>
          if is_some (Concept_Type.concept_holds ctxt s) then (NONE, ctxt)
          else
            ctxt
            |> assume_all
                [((Binding.empty, []),
                  [(HOLogic.mk_Trueprop (Concept_Package.holds base s), [])])]
            |>> (fn [(_, [th])] => SOME th | _ => NONE)
      | NONE => (NONE, ctxt));
    val (assumed, ctxt0) = obligation_context context;

    (* the values given are compared with those of the member (step 2), again under concept s
      where they differ: the equalities of those not found the same are proved first.  The
      member comes back on the parameters as it takes them; the name is entered *)

    val {equalities, define} =
      Concept_Type.define_instance context
        {family = SOME a, name = b', define = false, concept = concept, params = params,
         where_ = wheres, premises = [],
         conditions = SOME {assumed = Option.map (K ctxt0) assumed, given = K (K [])}}
        thy;
    fun defining agreed lthy =
      let
        val (s, lthy') =
          lthy |> Local_Theory.raw_theory_result (fn thy =>
            define agreed thy
            |> (fn ({term, ...}, thy') =>
                (term, enter_member reading (Concept_Type.Continued c_P) thy')));
        val ctxt =
          Proof_Context.transfer (Proof_Context.theory_of lthy') ctxt0 |> constrain_instance s;
        val equations = read_rewrites ctxt NONE ctxt rewrites;
        val ds = HOLogic.mk_Trueprop (Concept_Package.holds D s);
        val defined =
          pretty_no_constant (Proof_Context.theory_of lthy')
            {family = a, concept = D, continued = c_P};
        (*the rest of the obligation stated in the context of the obligation, with concept s
          as it assumes it*)
        fun state_in defined (assumed, ctxt) lthy2 =
          let
            val ctxt' = constrain_instance s ctxt;
            val concept_s =
              (case assumed of SOME th => th | NONE => the (Concept_Type.concept_holds ctxt' s));
          in
            ctxt' |> state_obligation
             {leading = [ds], dt = ds, equations = map #2 equations,
              stage = {concept = D, x = s, concept_x = concept_s, role = On_Continued}}
             (finish_member lthy2
               {binding = b', family = a, concept = D, assumed = assumed,
                bindings = map #1 equations, written = written, defined = defined})
          end;
        fun state_now lthy2 =
          state_in defined
            (assumed, Proof_Context.transfer (Proof_Context.theory_of lthy2) ctxt0) lthy2;
        fun state_later lthy2 = state_in [] (obligation_context (remake lthy2)) lthy2;
      in
        ({name = member_name a D, defined = defined, now = state_now, later = state_later},
          lthy')
      end;
  in obligation_of NONE reading equalities ctxt0 defining lthy end;

fun defined_cmd rewrites
    (reading as {context, remake, binding = b', host, concept as (_, D), params, conditions,
      wheres, written, clauses, member, ...}: reading) lthy =
  let
    val premises = read_premises reading;
    val table = table_of premises;
    (*the context of the obligation (step 3) made of a context of the declaration: the
      conditions assumed*)
    val assume_conditions =
      assume_all (map (fn ((a, _), prop) => ((a, []), [(prop, [])])) conditions) #> #2;
    val assumed = assume_conditions context;

    (* the constant (step 2): of the theory, under the name of the host or of the family; values
      that differ are compared again under the conditions: the equalities of those not found
      the same are proved first, in the context of the obligation, and the constant is defined
      from their theorems *)

    val {equalities, define} =
      Concept_Type.define_instance context
        {family = Option.map #family member, name = b', define = true, concept = concept,
         params = params, where_ = wheres, premises = map formula table,
         conditions =
          SOME
           {assumed = if null conditions then NONE else SOME assumed,
            given = fn eq => map #2 o given_from context eq premises}}
        (Proof_Context.theory_of lthy);
    fun defining agreed lthy =
      let
        val ((instance, x), lthy1) =
          lthy |> Local_Theory.raw_theory_result (fn thy =>
            define agreed thy
            |> (fn ({instance, term}, thy') =>
                ((instance, term),
                 thy'
                 |> enter_member reading (Concept_Type.Own (#name instance))
                 |> name_fields b' (#name instance))));
        (*before the proof, zone D checks the name of the constant
          (CONCEPT_DESIGN_C_INSTANCE.md 7.2)*)
        val lthy' = Defined.invoke (Context.Proof lthy1) (#name instance) lthy1;

        (* the obligation (step 3) *)

        (*of the context with the conditions assumed, in a theory with x: concept x = the hidden
          field, and concept x, which is a fact of the context of the obligation: by it the
          conditions concept x of the equations of x are closed, and what is left at the bottom
          of stage one; with that context*)
        fun with_concept assumed =
          let
            val ctxt0 = constrain_instance x assumed;
            val eq = concept_eq_at ctxt0 x (#concept_eq instance);
            val concept_x =
              concept_from eq table (map (Thm.assume o Thm.cterm_of ctxt0 o #prop) table);
          in (eq, concept_x, Concept_Reasoner.extract_concepts [concept_x] ctxt0) end;
        val (eq, concept_x, ctxt) =
          with_concept (Proof_Context.transfer (Proof_Context.theory_of lthy') assumed);
        val thy' = Proof_Context.theory_of ctxt;
        (*The member s that the instance continues is its source.  Where the hidden field of s is
          not True, the command states A ==> D x and then A, which says the concept of that
          member of s (5.6): the conditions of that member are proved under A, and the
          implication concept x ==> concept s for the type layer comes of A*)
        val continued_source =
          (case member of
            SOME {continued = SOME (layer, {concept = (_, P), ...}), ...} =>
              let
                val views =
                  map dest_Const_name (the (Concept_Type.views_to thy' (fastype_of x) layer));
              in
                (case find_first (fn {path, ...}: Concept_Type.source => path = views)
                    (#sources instance) of
                  SOME {term = s, ...} =>
                    if is_none (Concept_Type.concept_holds ctxt s) then SOME (P, s) else NONE
                | NONE => NONE)
              end
          | _ => NONE);
        val ancestor =
          continued_source
          |> Option.map (fn (P, s) => HOLogic.mk_Trueprop (Concept_Package.holds P s));
        val implications =
          implications thy' x (given_of premises)
           {ancestor = Option.map #2 continued_source};

        (* the equations of rewrites (step 3) *)

        (*the context that judges an equation assumes the implications which the type layer gets
          after the proof*)
        val judging = ctxt |> Concept_Type.assume_implications (map #prop implications);
        val equations = read_rewrites ctxt (SOME (#name instance, clauses)) judging rewrites;

        val dx = HOLogic.mk_Trueprop (Concept_Package.holds D x);
        val c = #name instance;
        val defined = pretty_defined (Proof_Context.theory_of lthy') c;
        fun state_in defined (eq, concept_x, ctxt) lthy2 =
          ctxt |> state_obligation
           {leading = (case ancestor of SOME A => [Logic.mk_implies (A, dx), A] | NONE => [dx]),
            dt = dx, equations = map #2 equations,
            stage =
             {concept = D, x = x, concept_x = concept_x,
              role = Declared}}
           (finish lthy2
             {binding = b', concept = D, instance = instance, x = x, premises = premises,
              conditional = not (null conditions), eq = eq, concept_x = concept_x,
              bindings = map #1 equations, implications = implications, written = written,
              defined = defined});
        fun state_now lthy2 =
          state_in defined
            (eq, concept_x, Proof_Context.transfer (Proof_Context.theory_of lthy2) ctxt) lthy2;
        fun state_later lthy2 =
          state_in []
            (with_concept
              (remake lthy2
               |> Context_Position.set_visible false
               |> assume_conditions
               |> Context_Position.restore_visible lthy2)) lthy2;
      in
        ({name = c, defined = defined, now = state_now, later = state_later}, lthy')
      end;
  in obligation_of (Option.map #1 host) reading equalities assumed defining lthy end;

fun instance_cmd (spec as {rewrites, ...}: spec) lthy : Proof.state =
  let
    val reading = read_spec spec lthy;
  in
    if defines_none (Proof_Context.theory_of lthy) reading then member_cmd rewrites reading lthy
    else defined_cmd rewrites reading lthy
  end;

val _ =
  Outer_Syntax.local_theory_to_proof \<^command_keyword>\<open>concept_instance\<close>
    "declare an instance of a concept" (spec >> instance_cmd);



(** the context of an instance **)

(*the instance that a written name means: the constant of an instance, or a member of a family
  that defines no constant, by its name as written*)
fun instance_named thy xname =
  find_first (Symtab.defined (Declarations.get thy)) [Sign.intern_const thy xname, xname];

(*The theorem of the declaration of an instance, concept t ==> D t or D t, with its schematic
  variables fixed; the instance term t and the name of D*)
fun declaration_of thy x =
  let
    val {path, theorem, ...} = the (Symtab.lookup (Declarations.get thy) x);
    val th = Thm.unvarify_global thy (Concept_Type.stored_in thy theorem);
    val (D, t) = Term.dest_comb (HOLogic.dest_Trueprop (Thm.concl_of th));
  in {segments = path, theorem = th, term = t, concept = dest_Const_name D} end;

(*the instance term of an instance and its concept, without the rule of its context*)
fun instance_term_and_concept thy x =
  let val {term, concept, ...} = declaration_of thy x in (term, concept) end;

(*What the context of an instance fixes and assumes (instance-context plan, section 1), from
  the theorem from concept t to the declared concept D t: x.of_concept for an instance with a
  constant, the fact of a member that defines none.  segments: those of the binding of the
  instance; fixes: the variables of the instance term t, in the order of the parameters;
  rule: concept t ==> D t, whose premise the context assumes whole, or D t alone where the
  theorem has no such premise or the hidden field of t is True; axiom: the name of D t in the
  context, the last segment with _axiom.  D t is the one fact that goes through assumption
  destruction*)
fun instance_elements thy x =
  let
    val {segments, theorem = th, term = t, ...} = declaration_of thy x;
    val fixes =
      (case Concept_Type.get_instance thy x of
        SOME {params, ...} => map dest_Free params
      | NONE => rev (Term.add_frees t []));
    val rule =
      if Thm.no_prems th then th
      else
        (case Concept_Type.concept_holds (Proof_Context.init_global thy) t of
          SOME holds => Thm.implies_elim th holds
        | NONE => th);
  in
    {segments = segments, fixes = fixes, term = t, rule = rule,
     axiom = Binding.name (List.last segments ^ "_axiom")}
  end;

(*The lookup chain of the context of an instance after its own prefixes.  For an instance in a
  concept: that of its host.  For a global instance: the prefixes of the members with the same
  constant at the head of their structure terms, whose concepts are on the parent chain of its
  own, in its order (a concept before every concept that it reaches), then the lookup chain of
  its concept (the owner, 2026-11-12); an instance in no family has no such members.  The
  structure terms are not compared: members declared on different types count too (the owner,
  2026-12-05)*)
fun instance_chain thy x =
  (case host_concept thy x of
    SOME C => Concept_Package.qualifiers thy C
  | NONE =>
      let
        val D = #2 (instance_term_and_concept thy x);
        val c = the_default x (continued_of thy x);
        (*each by the name of its context, with its concept*)
        val same_head =
          fold (fn (name, {concept, head, ...}: Concept_Type.member) =>
            (case head of
              Concept_Type.Own c' => c' = c ? cons (c', concept)
            | Concept_Type.Continued c' => c' = c ? cons (name, concept)))
            (Concept_Type.members thy) [];
      in
        (Concept_Package.parent_chain thy D |> maps (fn C =>
          same_head
          |> filter (fn (_, C') => C' = C)
          |> maps (Concept_Package.recorded_prefixes thy o #1))) @
        Concept_Package.qualifiers thy D
      end);

(*the named target of the context of an instance*)
fun instance_block thy x : Concept_Package.block =
  let
    val {segments, fixes, rule, axiom, ...} = instance_elements thy x;
    val name = extern_instance (Proof_Context.init_global thy) x;
  in
    {whose = Concept_Package.Instance_Context {instance = x, axiom = axiom, rule = rule},
     path = segments, name = name, fixes = fixes,
     chain = fn thy' => instance_chain thy' x,
     (*the approved texts*)
     errors =
      {global_interpretation =
        "global_interpretation cannot be used in the context of the instance " ^ quote name ^
        "\nPlease use interpretation instead, whose facts last until the end of this context, " ^
        "or write global_interpretation outside the context of the instance",
       sublocale =
        "sublocale cannot be used in the context of the instance " ^ quote name ^
        ": an instance is not a locale\n" ^
        "Please use interpretation instead, whose facts last until the end of this context"}}
  end;

(*a name that a user writes for a target, which is not that of a concept, is tried as the name
  of an instance; reported at the name as the constant of the instance, as a locale is (a
  member that defines no constant has none)*)
val _ =
  Theory.setup (Context.theory_map (Named_Target.Other_Target.add 1 (fn (thy, (xname, pos)) =>
    fn NONE =>
        instance_named thy xname |> Option.map (fn x =>
          (if Sign.declared_const thy x
           then
             Context_Position.reports_global thy
               (map (pair pos) (Name_Space.markups (Sign.const_space thy) x))
           else ();
           Concept_Package.target (instance_block thy x)))
     | some => some)));


(** printing instances **)

(*the instances declared of a concept*)
fun instances_of_concept thy D =
  Concept_Type.instances thy
  |> filter (fn {concept = (_, D'), ...}: Concept_Type.instance => D' = D);

(*the instances of a concept, and the members of a family, those that define no constant among
  them: by their names as they are written, in the order of the names*)
fun names_of_concept ctxt D =
  sort_strings
    (map (Proof_Context.extern_const ctxt o #name)
      (instances_of_concept (Proof_Context.theory_of ctxt) D));

fun names_of_family ctxt a =
  let val thy = Proof_Context.theory_of ctxt in
    sort_strings
      (map (Proof_Context.extern_const ctxt o #name) (instances_of_family thy a) @
        filter (is_some o continued_of thy) (members_of_family thy a))
  end;

(*one line for each name; nothing for none*)
fun print_names names =
  if null names then () else Pretty.writeln (Pretty.chunks (map Pretty.str names));

fun print_command keyword comment bad print =
  Outer_Syntax.command keyword comment
    (Concept_Package.cut_with bad (Parse.position Parse.name) --|
      Concept_Package.cut_with bad (Scan.ahead Parse.eof)
      >> (fn x => Toplevel.keep (fn state => print (Toplevel.context_of state) x)));

(*the type of a concept names it.  A name that is no type gets the error of Isabelle, a type
  that names no concept is an unknown concept*)
val _ =
  print_command \<^command_keyword>\<open>print_instances_of_concept\<close>
    "print the instances of a concept" of_concept_syntax (fn ctxt => fn (xname, pos) =>
      let
        val (T, reports) =
          Proof_Context.check_type_name {proper = true, strict = false} ctxt (xname, pos);
        val _ = Context_Position.reports ctxt reports;
      in
        (case Concept_Package.dest_written (Proof_Context.theory_of ctxt) T of
          SOME (_, D) => print_names (names_of_concept ctxt D)
        | NONE => unknown_concept (quote xname ^ Position.here pos))
      end);

(*the approved text*)
val _ =
  print_command \<^command_keyword>\<open>print_instances_of_family\<close>
    "print the instances of a family" of_family_syntax (fn ctxt => fn (a, pos) =>
      let val thy = Proof_Context.theory_of ctxt in
        if is_family thy a then print_names (names_of_family ctxt a)
        else error ("Unknown family " ^ quote a ^ Position.here pos)
      end);

end;
