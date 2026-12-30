(*  Title:      concept_print.ML

The command print_concept: what a concept is made of, put together from what is stored and
printed in the block of the concept, so that it is the same wherever it is asked.  Its head, its
components with the symbols that stand for them, its own assumptions, its nested instances, and
the symbols that stand for none of these (zone A's design 7.12).
*)

signature CONCEPT_PRINT =
sig
  type component =
   {name: string, const: string, concept: string,
    line: Pretty.T, symbols: Pretty.T list, where_: Pretty.T list}
  type instance =
   {name: string, head: Pretty.T, where_: Pretty.T list, if_: Pretty.T list, for_: Pretty.T list}
  type print =
   {head: Pretty.T, components: component list, assumes: Pretty.T list,
    instances: instance list, other_symbols: Pretty.T list, abbrevs: Pretty.T list}
  val print_of: theory -> string -> print
  val pretty: print -> Pretty.T
end;

structure Concept_Print: CONCEPT_PRINT =
struct

(*every Pretty.T is a piece of one line.  component: name, its constant, the concept declaring
  it; line: name :: "type"; symbols: the annotations of the symbols standing for it.  instance:
  head: name: "type", with = t where one term gives it as a whole*)
type component =
 {name: string, const: string, concept: string,
  line: Pretty.T, symbols: Pretty.T list, where_: Pretty.T list};
type instance =
 {name: string, head: Pretty.T, where_: Pretty.T list, if_: Pretty.T list, for_: Pretty.T list};
type print =
 {head: Pretty.T, components: component list, assumes: Pretty.T list,
  instances: instance list, other_symbols: Pretty.T list, abbrevs: Pretty.T list};


(** the parts **)

fun spaced prts = Pretty.block (separate (Pretty.str " ") prts);

fun clause_item ctxt (path, t) =
  spaced [Pretty.str (space_implode "." path), Pretty.str "=", Syntax.pretty_term ctxt t];

(*a: prt*)
fun labelled a prt = spaced [Pretty.str (a ^ ":"), prt];

(*x :: "T"*)
fun typed ctxt (x, T) =
  spaced [Pretty.str x, Pretty.str "::", Pretty.quote (Syntax.pretty_typ ctxt T)];

(*the head: concept, the option no_type_reuse where it gave the concept its type, the type
  parameters, the name, and the major parent*)
fun pretty_head ctxt name =
  let
    val thy = Proof_Context.theory_of ctxt;
    val {args, parent, ...} = Concept_Type.the_info thy name;
    fun arg (a, S) =
      if S = Sign.defaultS thy then Pretty.str a
      else Pretty.block [Pretty.str (a ^ "::"), Syntax.pretty_sort ctxt S];
    val args' =
      (case args of
        [] => []
      | [(a, S)] =>
          if S = Sign.defaultS thy then [Pretty.str a] else [Pretty.enclose "(" ")" [arg (a, S)]]
      | _ => [Pretty.enclose "(" ")" (Pretty.commas (map arg args))]);
    val option = if Concept_Type.no_type_reuse thy name then [Pretty.str "(no_type_reuse)"] else [];
    val parent' =
      (case parent of
        SOME (Ts, P) => [Pretty.str "=", Pretty.quote (Syntax.pretty_typ ctxt (Type (P, Ts)))]
      | NONE => []);
  in
    spaced
      (Pretty.keyword1 "concept" :: option @ args' @ [Pretty.str (Long_Name.base_name name)] @
        parent')
  end;

(*its own assumptions: each proposition of the rule C ?S ==> P as P of S, its variables fixed,
  under the base name of the assumption*)
fun pretty_assumes ctxt name S =
  let
    val thy = Proof_Context.theory_of ctxt;
    val concept_S = HOLogic.mk_Trueprop (Concept_Package.holds name S);
    fun prop rule =
      let
        val (premise, body) = Logic.dest_implies (Thm.prop_of rule);
        val env = Pattern.match thy (premise, concept_S) (Vartab.empty, Vartab.empty);
      in hd (#1 (Variable.import_terms true [Envir.subst_term env body] ctxt)) end;
    fun assumption {kind = Concept_Package.Major _, ...} = NONE
      | assumption {kind = Concept_Package.View _, ...} = NONE
      | assumption ({name = SOME (a, _), rule, ...}: Concept_Package.component) =
          SOME (labelled (Long_Name.base_name a) (Syntax.pretty_term ctxt (prop rule)))
      | assumption _ = NONE;
  in map_filter assumption (#components (Concept_Package.the_concept thy name)) end;

(*the nested instances whose host is the concept, by their base names, as zone C's record of
  each declaration has them, the values of the where clauses from the type layer; the terms over
  the parameters of the instance, the structure of the host being S.  The where clauses are
  printed with the structure written, the conditions in the block; in both the instance's other
  parameters are fixed*)
fun pretty_instances ctxt explicit name =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun instance ({name = x, concept = (Ts, D), if_, for_, ...}
        : Concept_Instance.declared_instance) =
      let
        val {params, ...} = the (Concept_Type.get_instance thy x);
        val fixes = map ((fn (y, T) => (Binding.name y, SOME T, NoSyn)) o dest_Free) (tl params);
        val (_, explicit') = Proof_Context.add_fixes fixes explicit;
        val (_, block) = Proof_Context.add_fixes fixes ctxt;
        fun pretty_parent (Us, E) = Pretty.quote (Syntax.pretty_typ ctxt (Type (E, Us)));
        val short = Long_Name.base_name x;
        val name_typ = labelled short (pretty_parent (Ts, D));
        val (head, where_) =
          (case Concept_Type.instance_where_clauses thy x of
            Concept_Type.Where_Whole t =>
              (spaced [name_typ, Pretty.str "=", Syntax.pretty_term explicit' t], [])
          | Concept_Type.Where_Clauses clauses =>
              (name_typ, map (clause_item explicit') clauses));
        fun condition (a, Concept_Instance.Structure_Clause p) = labelled a (pretty_parent p)
          | condition (a, Concept_Instance.Proposition_Clause prop) =
              labelled a (Syntax.pretty_term block prop);
      in
        {name = short, head = head, where_ = where_, if_ = map condition if_,
         for_ = map (typed ctxt o dest_Free) for_}
      end;
  in
    Concept_Instance.declared_instances thy
    |> filter (fn {host, ...} => host = SOME name)
    |> map instance
    |> sort (string_ord o apply2 #name)
  end;


(** what print_concept prints **)

(*the terms of the block fold its term bindings, whatever the option is where it is asked: the
  last lines give each*)
fun print_of thy name =
  let
    val ctxt =
      Named_Target.init_other []
        (Concept_Package.target (Concept_Package.concept_block thy name)) thy
      |> Config.put Show_Term_Bindings.show_term_bindings true;
    val S = Concept_Notation.structure_of thy name;
    val (s, sT) = dest_Free S;
    (*no implicit structure, S fixed: the structure is written*)
    val (_, explicit) =
      Proof_Context.add_fixes [(Binding.name s, SOME sT, NoSyn)] (Proof_Context.init_global thy);
    val notations = Concept_Notation.notations ctxt {names = false};
    fun annotation key =
      Pretty.enclose "(" ")" [Pretty.str (Concept_Notation.key_annotation thy key (SOME s) quote)];
    val components = Concept_Type.components thy name;
    val terms = map #term components;
    fun own ({term, concept, ...}: Concept_Notation.candidate) t =
      is_some concept andalso term aconv t;
    fun component ({name = x, const, concept, term, parent, where_}: Concept_Type.component) =
      let
        val T = (case parent of SOME (Ts, D) => Type (D, Ts) | NONE => fastype_of term);
        val keys = notations |> filter (fn (_, cands) => exists (fn c => own c term) cands);
      in
        {name = x, const = const, concept = concept,
         line = typed ctxt (x, T),
         symbols = map (annotation o #1) keys,
         where_ = map (clause_item explicit) where_}
      end;
    (*per key, the candidates that stand for no component, what the type has of its own apart*)
    val other_symbols =
      notations |> maps (fn (key, cands) =>
        (case filter (fn c => is_some (#concept c) andalso not (exists (own c) terms)) cands of
          [] => []
        | rest => map Pretty.str (Concept_Notation.key_lines ctxt (key, rest))));
  in
    {head = pretty_head ctxt name, components = map component components,
     assumes = pretty_assumes ctxt name S, instances = pretty_instances ctxt explicit name,
     other_symbols = other_symbols,
     abbrevs = map Pretty.str (Concept_Notation.abbrevs_lines ctxt (Concept_Notation.abbrevs ctxt))}
  end;


(** the layout **)

(*a clause: one item on the line of its keyword; several each on a line of its own below it,
  indented by two; none, no line*)
fun clause _ [] = []
  | clause keyword [item] = [spaced [Pretty.keyword2 keyword, item]]
  | clause keyword items = Pretty.keyword2 keyword :: map (Pretty.indent 2) items;

(*a line followed by a clause, which begins on that line: that line, and the lines below it*)
fun with_clause line keyword items =
  (case clause keyword items of
    [] => (line, [])
  | first :: rest => (spaced [line, first], rest));

fun section _ [] = []
  | section title lines = Pretty.str title :: lines;

fun pretty ({head, components, assumes, instances, other_symbols, abbrevs}: print) =
  let
    fun component_lines ({line, symbols, where_, ...}: component) =
      let val (first, rest) = with_clause (spaced (line :: symbols)) "where" where_
      in first :: rest end;
    (*the lines after the first of an instance start where its head does*)
    fun instance_lines ({head, where_, if_, for_, ...}: instance) =
      let val (first, rest) = with_clause head "where" where_ in
        spaced [Pretty.str "-", first] ::
          map (Pretty.indent 2) (rest @ clause "if" if_ @ clause "for" for_)
      end;
  in
    Pretty.chunks
      (head ::
        map (Pretty.indent 2) (maps component_lines components) @
        clause "assumes" assumes @
        section "instances" (maps instance_lines instances) @
        section "other symbols" (map (Pretty.indent 2) other_symbols) @
        abbrevs)
  end;


(** the command **)

val _ =
  Outer_Syntax.command \<^command_keyword>\<open>print_concept\<close>
    "print what a concept is made of"
    (Parse.name_position >> (fn name =>
      Toplevel.keep (fn state =>
        let val thy = Toplevel.theory_of state
        in Pretty.writeln (pretty (print_of thy (Concept_Package.check_concept thy name))) end)));

end;
