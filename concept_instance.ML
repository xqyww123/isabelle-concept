(*  Title:      concept_instance.ML

The commands on instances: concept_instance, concept_family, print_instances_of_concept and
print_instances_of_family.  Here are their syntax, the families, and what is checked on the
names of a declaration alone.  The command concept_instance does not declare an instance yet.
*)

signature CONCEPT_INSTANCE =
sig
  datatype where_clause =
    Field of Concept_Package.clause
  | Named of binding * string
  type spec =
   {name: binding, concept: string * Position.T, others: string option,
    where_: where_clause list, rewrites: (Attrib.binding * string) list,
    if_: (binding * string) list, for_: (binding * string option * mixfix) list}
  val spec: spec parser
  val instance_cmd: spec -> local_theory -> Proof.state
  val is_family: theory -> string -> bool
  val declare_family: binding -> theory -> theory
  val instances_of_concept: theory -> string -> Concept_Type.instance list
  val instances_of_family: theory -> string -> Concept_Type.instance list
end;

structure Concept_Instance: CONCEPT_INSTANCE =
struct

(** syntax **)

(*the text for a command, at the token that does not fit*)
fun bad_syntax command example pos =
  cat_lines
    (("Bad syntax" ^ Position.here pos ^ ". The correct syntax of " ^ command ^ " is:") ::
      example);

fun cut_with bad parser =
  Scan.!! (fn (toks: Token.T list, _) => fn () =>
    bad (case toks of tok :: _ => Token.pos_of tok | [] => Position.none)) parser;

(*the approved text*)
val instance_syntax =
  bad_syntax "concept_instance"
   ["  concept_instance int: group where carrier = \"UNIV\"  mult = \"(+)\"  one = \"0\"" ^
      "  inv = \"uminus\"",
    "  concept_instance (in group) sub: group",
    "    where carrier = H  mult = mult  one = one  inv = inv",
    "    if closed: \"\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> " ^
      "x * y \<in> H\" and one_in: \"\<one> \<in> H\"",
    "    for H :: \"'a set\"",
    "Every if clause has a name"];

(*the approved texts*)
val family_syntax = bad_syntax "concept_family" ["  concept_family int"];
val of_concept_syntax =
  bad_syntax "print_instances_of_concept" ["  print_instances_of_concept group"];
val of_family_syntax =
  bad_syntax "print_instances_of_family" ["  print_instances_of_family int"];


(* concept_instance *)

(*a where clause: path = "term", or name: "term", which stands for all fields and adds an
  assumption of that name*)
datatype where_clause =
  Field of Concept_Package.clause
| Named of binding * string;

(*what follows the command and its target.  concept: the type naming it, as written; others:
  the term after =, short for the clause others = term; if_: one string each, a type or a
  proposition, which only reading tells apart*)
type spec =
 {name: binding, concept: string * Position.T, others: string option,
  where_: where_clause list, rewrites: (Attrib.binding * string) list,
  if_: (binding * string) list, for_: (binding * string option * mixfix) list};

local

fun cut parser = cut_with instance_syntax parser;

(*as in a header, a path followed by neither = nor : is no clause*)
val where_clause =
  Concept_Package.path :|-- (fn path =>
    Parse.$$$ "=" |-- cut Parse.term >> (fn t => Field (path, t)) ||
    (case path of
      [x] => Parse.$$$ ":" |-- cut Parse.term >> (fn t => Named (Binding.make x, t))
    | _ => Scan.fail));

val rewrite = Parse_Spec.opt_thm_name ":" -- cut Parse.prop;

val if_clause = cut Concept_Package.name --| cut (Parse.$$$ ":") -- cut Parse.prop;

in

(*the clauses in their one order, each at most once, up to the end of the command*)
val spec: spec parser =
  cut Concept_Package.name --| cut (Parse.$$$ ":") -- cut (Parse.position Parse.typ) --
  Scan.option (Parse.$$$ "=" |-- cut Parse.term) --
  Scan.optional (Parse.where_ |-- cut (Scan.repeat1 where_clause)) [] --
  Scan.optional (Parse.$$$ "rewrites" |-- Parse.and_list1 rewrite) [] --
  Scan.optional (Parse.$$$ "if" |-- Parse.and_list1 if_clause) [] --
  Parse.for_fixes --| cut (Scan.ahead Parse.eof)
  >> (fn ((((((b, D), others), where_), rewrites), if_), for_) =>
    {name = b, concept = D, others = others, where_ = where_, rewrites = rewrites, if_ = if_,
     for_ = for_});

end;

(*the names that an instance binds by itself; the approved texts*)
fun check_reserved ({where_, rewrites, if_, ...}: spec) =
  let
    fun check what names b =
      if member (op =) names (Binding.name_of b) then
        error ("The name " ^ quote (Binding.name_of b) ^
          " is reserved and cannot be used as the name of " ^ what)
      else ();
    val assumptions = map_filter (fn Named (b, _) => SOME b | Field _ => NONE) where_ @ map #1 if_;
  in
    List.app (check "an assumption" ["ambient", "rewrites", "of_concept"]) assumptions;
    List.app (check "a rewrite equation" ["rewrites"] o #1 o #1) rewrites
  end;

(*TEMPORARY: the command only checks the names; its error is a placeholder, no approved text,
  until the declaration of an instance is written*)
fun instance_cmd (spec: spec) (_: local_theory) : Proof.state =
  (check_reserved spec; error "concept_instance is not implemented yet");

val _ =
  Outer_Syntax.local_theory_to_proof \<^command_keyword>\<open>concept_instance\<close>
    "declare an instance of a concept" (spec >> instance_cmd);



(** families **)

(*the qualifiers declared as families, each with the position of its first declaration.  A
  family is known by its name as written: two theories that each declare it mean the same one*)
structure Families = Theory_Data
(
  type T = Position.T Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.merge (K true);
);

fun is_family thy a = Symtab.defined (Families.get thy) a;

(*the global instances outside any family that are named a: the constant of such an instance
  has this name under that of its theory alone*)
fun plain_instances thy a =
  Concept_Type.instances thy |> filter (fn {name, family, ...}: Concept_Type.instance =>
    is_none family andalso (case Long_Name.explode name of [_, x] => x = a | _ => false));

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
    val another = "Use another name for the family";
    fun clash [] = ()
      | clash [i] =
          let
            val head =
              cannot ^ " because " ^ here i ^ " is already an instance of " ^
                quote (concept_of i);
          in
            if theory_of i = Context.theory_base_name thy then
              error (head ^ "\nDeclare the family before that instance, and the instance " ^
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
    else (clash (plain_instances thy a); Families.map (Symtab.update (a, Binding.pos_of b)) thy)
  end;

val _ =
  Outer_Syntax.command \<^command_keyword>\<open>concept_family\<close>
    "declare a family of instances"
    (cut_with family_syntax Concept_Package.name --| cut_with family_syntax (Scan.ahead Parse.eof)
      >> (Toplevel.theory o declare_family));



(** printing instances **)

(*the instances declared of a concept*)
fun instances_of_concept thy D =
  Concept_Type.instances thy
  |> filter (fn {concept = (_, D'), ...}: Concept_Type.instance => D' = D);

(*the members of a family that have a constant*)
fun instances_of_family thy a =
  Concept_Type.instances thy
  |> filter (fn {family, ...}: Concept_Type.instance => family = SOME a);

(*one line for each instance, its name as it is written*)
fun print_instances ctxt (instances: Concept_Type.instance list) =
  if null instances then ()
  else
    Pretty.writeln (Pretty.chunks (map Pretty.str
      (sort_strings (map (Proof_Context.extern_const ctxt o #name) instances))));

fun print_command keyword comment bad print =
  Outer_Syntax.command keyword comment
    (cut_with bad (Parse.position Parse.name) --| cut_with bad (Scan.ahead Parse.eof)
      >> (fn x => Toplevel.keep (fn state => print (Toplevel.context_of state) x)));

(*the type of a concept names it; an unknown name gets the error of the type layer, with the
  name as it is written*)
val _ =
  print_command \<^command_keyword>\<open>print_instances_of_concept\<close>
    "print the instances of a concept" of_concept_syntax (fn ctxt => fn (xname, _) =>
      let
        val thy = Proof_Context.theory_of ctxt;
        val name = Sign.intern_type thy xname;
        val known = is_some (Concept_Type.get_info thy name);
        val {name = D, ...} = Concept_Type.the_info thy (if known then name else xname);
      in print_instances ctxt (instances_of_concept thy D) end);

(*the approved text*)
val _ =
  print_command \<^command_keyword>\<open>print_instances_of_family\<close>
    "print the instances of a family" of_family_syntax (fn ctxt => fn (a, pos) =>
      let val thy = Proof_Context.theory_of ctxt in
        if is_family thy a then print_instances ctxt (instances_of_family thy a)
        else error ("Unknown family " ^ quote a ^ Position.here pos)
      end);

end;
