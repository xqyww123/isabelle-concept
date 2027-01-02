(*  Title:      tests/overloaded_syntax_test.ML

What the tests of overloaded syntax share: the grammar and the registry of a theory, commands run
on a theory given as a value, theories begun on given imports, readings that must give no
message, and printed texts that are read back.  After thread_messages.ML.
*)

signature OVERLOADED_SYNTAX_TEST =
sig
  val check: string -> string -> bool -> unit
  val message: (unit -> 'a) -> string option
  val first_line: string option -> string option
  val print_in: string list -> Proof.context -> term -> string
  val print: Proof.context -> term -> string
  val productions_of: Syntax.syntax -> string -> Syntax_Ext.xprod list
  val own_infixes: Syntax.syntax -> string -> int
  val constants: theory -> string -> (string list * string list) option
  val in_force: theory -> string -> string
  val targets: theory -> string -> string list
  val mixfix_warnings: string list -> string list
  val commands: theory -> string -> Toplevel.state -> Toplevel.state
  val run_state: theory -> string -> Toplevel.state * string list
  val run: theory -> string -> theory * string list
  val theory: theory -> string -> theory
  val begin: string -> theory list -> theory * string list
  val child: string -> theory -> theory
  val finished: string -> theory list -> string -> theory
  val reads: Proof.context -> string * string -> bool
  val reads_prop: Proof.context -> string * string -> bool
  val ambiguous: Proof.context -> string -> bool
  val prints_in: string list -> Proof.context -> string * string -> unit
  val prints: Proof.context -> string * string -> unit
end;

structure Overloaded_Syntax_Test: OVERLOADED_SYNTAX_TEST =
struct

fun check test name b = if b then () else error (test ^ ": failed: " ^ name);

(*the message of the error that f raises*)
fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));

(*without the line that the toplevel adds: At command ...*)
val first_line = Option.map (hd o split_lines);

(*t as it prints in the print modes*)
fun print_in modes ctxt t =
  Protocol_Message.clean_output (Print_Mode.setmp modes (Syntax.string_of_term ctxt) t);
val print = print_in [];


(* the grammar and the registry *)

fun target (Syntax_Ext.XProd (_, _, c, _)) = c;

(*the productions of a logical constant, plain or indexed, its sections among them*)
fun productions_of syn c =
  let val c' = Lexicon.mark_const c
  in Syntax.get_xprods (member (op =) [c', Lexicon.mark_indexed c'] o target) syn end;

(*the number of the productions of a symbol's own that are an infix*)
fun own_infixes syn key =
  syn |> Syntax.get_xprods (fn xprod =>
    target xprod = key andalso
    (case Concept_Notation.key_of_xprod xprod of
      [Concept_Notation.Term_Slot, _, Concept_Notation.Term_Slot] => true
    | _ => false))
  |> length;

(*the original and the displaced indexed constants of a symbol, sorted*)
fun constants thy key =
  Concept_Notation.registration thy key |> Option.map (fn {originals, indexed, ...} =>
    (sort_strings originals, sort_strings indexed));

(*the annotation in force of a symbol*)
fun in_force thy key = Concept_Notation.key_annotation thy key NONE cartouche;

(*the targets of the record of a symbol, latest first*)
fun targets thy key =
  Concept_Notation.recorded thy key |> map (fn xprod =>
    (case try Lexicon.unmark_const (target xprod) of SOME c => c | NONE => target xprod));

val mixfix_warnings = filter (String.isPrefix "The mixfix syntax");


(* commands and theories *)

fun commands thy text =
  fold Toplevel.command_exception
    (Outer_Syntax.parse_text thy (K {skip_theory = false, theory = thy}) Position.start text);

(*the commands of a text run on a theory, its positions from line 1, with the warnings*)
fun run_state thy text =
  Thread_Messages.warnings (fn () =>
    commands thy text (Toplevel.make_state (SOME (Context.Theory thy))));

fun run thy text = run_state thy text |>> Toplevel.theory_of;
fun theory thy text = #1 (run thy text);

fun begin name imports =
  Thread_Messages.warnings (fn () => Theory.begin_theory (name, Position.none) imports);

(*a theory that imports thy alone, which is not finished yet: a finished one is imported by begin,
  for finishing it again makes another theory of its name*)
fun child name thy = #1 (begin name [Theory.end_theory thy]);

(*a theory with these imports and commands, to be imported*)
fun finished name imports text = Theory.end_theory (theory (#1 (begin name imports)) text);


(* reading *)

fun silently f = (case Thread_Messages.warnings f of (x, []) => SOME x | _ => NONE);

(*s and e are read as the same term, with no message*)
fun reads_by read (ctxt: Proof.context) (s, e) =
  (case silently (fn () => read ctxt s) of
    SOME t => t aconv read ctxt e
  | NONE => false);

val reads = reads_by Syntax.read_term;
val reads_prop = reads_by Syntax.read_prop;

(*several parse trees: Isabelle's warning where one is type correct, else its error*)
fun ambiguous ctxt s =
  (case Exn.result Thread_Messages.warnings (fn () => Syntax.read_term ctxt s) of
    Exn.Res (_, ws) => exists (String.isPrefix "Ambiguous input") ws
  | Exn.Exn exn =>
      String.isPrefix "Ambiguous input" (Protocol_Message.clean_output (Runtime.exn_message exn)));


(* printing *)

(*the term that e is read as prints as s in the print modes, and s, its variables at their types,
  is read back as it, with no message*)
fun prints_in modes ctxt (s, e) =
  let
    val t = Syntax.read_term ctxt e;
    val printed = print_in modes ctxt t;
    val _ =
      if printed = s then ()
      else error (quote e ^ " prints as " ^ quote printed ^ ", expected " ^ quote s);
  in
    (case silently (fn () => Syntax.read_term (Variable.declare_term t ctxt) s) of
      SOME u => if t aconv u then () else error (quote s ^ " reads back as another term")
    | NONE => error (quote s ^ " reads back with a message"))
  end;

val prints = prints_in [];

end;
