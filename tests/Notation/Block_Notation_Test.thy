theory Block_Notation_Test
  imports Concept.Concept
begin

text \<open>Notation in a concept block (notation plan 6.15 "块里的 notation"; texts in 10.1 and 6.12
  D15).  Every failed check fails the build.\<close>

ML_file "../thread_messages.ML"

ML \<open>
fun check name b = if b then () else error ("Block_Notation_Test: failed: " ^ name);
fun reads ctxt s e = Syntax.read_term ctxt s aconv Syntax.read_term ctxt e;
(*the commands of a text run on a theory: the error, and the warnings given meanwhile*)
fun run thy text =
  let
    val (result, warnings) =
      Thread_Messages.warnings (fn () =>
        Exn.result (fn () =>
          fold Toplevel.command_exception
            (Outer_Syntax.parse_text thy (K {skip_theory = false, theory = thy}) Position.none text)
            (Toplevel.make_state (SOME (Context.Theory thy)))) ());
  in
    ((case result of
        Exn.Res _ => NONE
      | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn))),
     warnings)
  end;
\<close>

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"

context monoid
begin
notation mult (infixl "\<star>" 70)
ML \<open>
val _ = check "the symbol reads in the block" (reads \<^context> "x \<star> y" "monoid.mult \<S> x y");
\<close>
end

ML \<open>
val _ = check "the symbol is not in the theory's grammar"
  (not (can (Syntax.read_term \<^context>) "x \<star> y"));
val thy = \<^theory>;
val d15 = filter (String.isPrefix "The mixfix syntax");
val star = Concept_Notation.key_name
  [Concept_Notation.Term_Slot, Concept_Notation.Delimiter "\<star>", Concept_Notation.Term_Slot];
val here = Protocol_Message.clean_output (Position.here (#pos (the (Concept_Notation.registration thy star))));

val _ = check "no_notation in a concept block"
  (#1 (run thy "context monoid begin no_notation mult (infixl \"\<star>\" 70) end") =
    SOME "no_notation cannot be used in concept \"monoid\"\nPlease write no_notation outside the concept\nAt command \"no_notation\"");
val _ = check "a print mode in a concept block"
  (#1 (run thy "context monoid begin notation (output) mult (infixl \"\<star>\" 70) end") =
    SOME "\"notation (output)\" is unsupported in concept\nAt command \"notation\"");
val _ = check "a print mode as written"
  (#1 (run thy "context monoid begin notation (latex output) mult (infixl \"\<star>\" 70) end") =
    SOME "\"notation (latex output)\" is unsupported in concept\nAt command \"notation\"");
val _ = check "one unexpected free variable"
  (#1 (run thy "context monoid begin notation \"mult x\" (\"\<diamond>\") end") =
    SOME "Unexpected free variable \"x\" in the notation of \"mult x\"\nAt command \"notation\"");
val _ = check "two unexpected free variables"
  (#1 (run thy "context monoid begin notation \"mult x y\" (\"\<diamond>\") end") =
    SOME "Unexpected free variables \"x\" and \"y\" in the notation of \"mult x y\"\nAt command \"notation\"");
val _ = check "D15, one row"
  (run thy "context monoid begin notation mult (infixr \"\<star>\" 60) end" |> (fn (e, ws) =>
    is_none e andalso d15 ws =
      ["The mixfix syntax of \"\<star>\" is already specified as infixl \<open>\<star>\<close> 70" ^ here ^
       ", and the incompatible specification \"infixr \<open>\<star>\<close> 60\" in the notation of \"mult\" is ignored" ^
       "\nPlease use the attribute \"notation_precedence\" to give \"\<star>\" another precedence"]));
val _ = check "D15, two rows"
  (run thy "context monoid begin notation mult (infixr \"\<star>\" 60) and carrier (\"\<C>\") and mult (infix \"\<star>\" 50) end"
    |> (fn (e, ws) =>
      is_none e andalso d15 ws =
        [cat_lines
          ["The mixfix syntax of the following symbols is already specified, and the incompatible specifications are ignored:",
           "  \"\<star>\"    infixl \<open>\<star>\<close> 70" ^ here ^ "   ignored: infixr \<open>\<star>\<close> 60 in the notation of \"mult\"",
           "  \"\<star>\"    infixl \<open>\<star>\<close> 70" ^ here ^ "   ignored: infix \<open>\<star>\<close> 50 in the notation of \"mult\"",
           "Please use the attribute \"notation_precedence\" to give a symbol another precedence"]]));
\<close>

text \<open>The term of the block's notation is read as any term of the block, a bare name included
  (design D 2.9, section 14 item 81): a component whose base name Isabelle also reads as a
  theory-level constant, declared after the concept.\<close>

concept 'a bmagma = bmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes trivial: "True"

consts bmul :: "nat \<Rightarrow> nat \<Rightarrow> nat"

ML \<open>
(*the type is left open: 12.2's paragraph for a name; the line of the block's structure has no
  position*)
val _ = check "a bare name that Isabelle also reads as a constant"
  (#1 (run \<^theory> "context bmagma begin notation bmul (infixl \"\<odot>\" 70) end") =
    SOME (cat_lines
      ["Ambiguous name \"bmul\"",
       "Candidates:",
       "  bmagma.bmul \<S>             : 'a \<Rightarrow> 'a \<Rightarrow> 'a       (from \"bmagma \<S>\")",
       "  Block_Notation_Test.bmul  : nat \<Rightarrow> nat \<Rightarrow> nat    (without a structure)",
       "Please annotate \"bmul\" with its type",
       "At command \"notation\""]));
\<close>

context bmagma
begin
notation "bmul\<^bsub>\<S>\<^esub>" (infixl "\<odot>" 70)
ML \<open>
val _ = check "the structure written: the symbol reads as the block's"
  (reads \<^context> "x \<odot> y" "bmagma.bmul \<S> x y");
\<close>
notation "bmul :: 'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl "\<otimes>" 70)
ML \<open>
val _ = check "the type annotated: the symbol reads as the block's"
  (reads \<^context> "x \<otimes> y" "bmagma.bmul \<S> x y");
\<close>
end

end
