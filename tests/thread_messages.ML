(*  Title:      tests/thread_messages.ML

The messages of a kind that one thread gives while a function runs, for the tests.  The hook of
a kind is replaced once and hands each message to the thread that asked for it, the others on
to the hook it replaced; it is never put back.  Unsynchronized.setmp on a hook, in two theories
running at a time, lets one put the hook of the other away or keep the other's messages.
*)

signature THREAD_MESSAGES =
sig
  val warnings: (unit -> 'a) -> 'a * string list
  val tracing: (unit -> 'a) -> 'a * string list
  val writelns: (unit -> 'a) -> 'a * string list
  val reports: (unit -> 'a) -> 'a * string list
  val reports_of: (string -> 'a) -> string -> string list
end;

structure Thread_Messages: THREAD_MESSAGES =
struct

fun hooked name (hook: (string list -> unit) Unsynchronized.ref) =
  {hook = hook,
   sinks =
    Synchronized.var ("Thread_Messages: " ^ name)
      ([]: (Isabelle_Thread.T * string list Unsynchronized.ref) list),
   installed = Synchronized.var ("Thread_Messages: hook of " ^ name) false};

val warning_hook = hooked "warning" Private_Output.warning_fn;
val tracing_hook = hooked "tracing" Private_Output.tracing_fn;
val writeln_hook = hooked "writeln" Private_Output.writeln_fn;
val report_hook = hooked "report" Private_Output.report_fn;

(*output: what is kept of a message*)
fun capture output {hook, sinks, installed} f =
  let
    fun install () =
      Synchronized.change installed (fn is_there =>
        (if is_there then ()
         else
           let val pass = ! hook in
             hook := (fn ss =>
               (case
                 AList.lookup Isabelle_Thread.equal (Synchronized.value sinks)
                   (Isabelle_Thread.self ())
                of
                 SOME messages => messages := output (implode ss) :: ! messages
               | NONE => pass ss))
           end;
         true));
    val self = Isabelle_Thread.self ();
    val messages = Unsynchronized.ref ([]: string list);
    fun leave () = Synchronized.change sinks (AList.delete Isabelle_Thread.equal self);
    val _ = install ();
    val _ = Synchronized.change sinks (cons (self, messages));
    val result = \<^try>\<open>f () finally leave ()\<close>;
  in (result, rev (! messages)) end;

fun warnings f = capture Protocol_Message.clean_output warning_hook f;
fun tracing f = capture Protocol_Message.clean_output tracing_hook f;
fun writelns f = capture Protocol_Message.clean_output writeln_hook f;
(*with their markup, which is all that a report is*)
fun reports f = capture I report_hook f;

(*what read reports on a text, as at line 1 of no file*)
fun reports_of read text =
  #2 (reports (fn () =>
    Options.strict_thread_update [Options.spec "pide_reports" "true"]
      (Print_Mode.setmp [Print_Mode.PIDE] read)
      (Syntax.implode_input
        (Input.source true text (Position.put_id "0" Position.start, Position.none)))));

end;
