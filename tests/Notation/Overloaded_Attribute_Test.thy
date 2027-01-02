theory Overloaded_Attribute_Test
  imports Concept.Concept
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md, 2.3): the
  attribute \<open>notation_precedence\<close>, which sets the production in force of a symbol (test 18).
  Commands run on values of theories (\<open>Overloaded_Syntax_Test\<close>), in which a position prints as its
  line.  Every failed check fails the build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

consts
  f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  g :: "int \<Rightarrow> nat \<Rightarrow> int"
  h :: "bool \<Rightarrow> nat \<Rightarrow> bool"

syntax "_my_syntax" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"  (infixl \<open>\<circledcirc>\<close> 70)

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Overloaded_Attribute_Test";
val thy0 = \<^theory>;
val [f, g, h] = [\<^const_name>\<open>f\<close>, \<^const_name>\<open>g\<close>, \<^const_name>\<open>h\<close>];
val dollar = "_infix_dollar";

(*x $ n ^ 2 is read as x $ (n ^ 2), at the types of f and g, by one production*)
fun at_75 thy =
  let val ctxt = Proof_Context.init_global thy in
    in_force thy dollar = "infixl \<open>$\<close> 75" andalso
    own_infixes (Sign.syntax_of thy) dollar = 1 andalso
    reads ctxt ("(x::nat) $ n ^ 2", "f x (n ^ 2)") andalso
    reads ctxt ("(i::int) $ n ^ 2", "g i (n ^ 2)")
  end;

(*2.8: f and g print by the production in force, with the parentheses that it needs*)
fun print_at_75 thy =
  [("x $ n ^ k", "f x (n ^ k)"), ("(x $ n) ^ k", "(f x n) ^ k"), ("i $ n ^ k", "g i (n ^ k)")]
  |> List.app (prints (Proof_Context.init_global thy));
fun print_at_90 thy =
  [("x $ (n ^ k)", "f x (n ^ k)"), ("x $ n ^ k", "(f x n) ^ k"), ("i $ (n ^ k)", "g i (n ^ k)")]
  |> List.app (prints (Proof_Context.init_global thy));
\<close>


section \<open>A displaced symbol\<close>

ML \<open>
val thy1 = theory thy0 "notation f (infixl \<open>$\<close> 90) notation g (infixl \<open>$\<close> 75)";
val _ = check "before it, 90" (in_force thy1 dollar = "infixl \<open>$\<close> 90");
val _ = print_at_90 thy1;

(*2.3: nothing is printed for the constants on the symbol*)
val (thy2, ws2) = run thy1 "declare\n  [[notation_precedence infixl \"$\" 75]]";
val _ = check ("no message at the line, got " ^ commas_quote ws2) (null ws2);
val _ = check "75 is in force" (at_75 thy2);
val _ = check "the same in a child" (at_75 (child "C" thy2));
val _ = List.app print_at_75 [thy2, child "C" thy2];
val _ = check "with a cartouche"
  (at_75 (theory thy1 "declare [[notation_precedence infixl \<open>$\<close> 75]]"));

(*the general form; the layout is its own*)
val _ = check "the general form"
  (at_75 (theory thy1 "declare [[notation_precedence (\"_ $ _\" [75, 76] 75)]]"));
val _ = check "an infix in parentheses"
  (at_75 (theory thy1 "declare [[notation_precedence (infixl \"$\" 75)]]"));

(*a later declaration joins and is read by it; the warning points to the attribute*)
val (thy3, ws3) = run thy2 "notation h (infixl \<open>$\<close> 90)";
val {pos, ...} = the (Concept_Notation.registration thy2 dollar);
val _ = check "the registration has the position of the attribute's annotation"
  (Position.line_of pos = SOME 2);
val _ = check ("the warning for h, got " ^ commas_quote ws3)
  (ws3 =
    ["The mixfix syntax of \"$\" is already specified as infixl \<open>$\<close> 75" ^
      Protocol_Message.clean_output (Position.here pos) ^
      ", and the incompatible specification \"infixl \<open>$\<close> 90\" \
      \in the notation of \"h\" is ignored" ^
      "\nPlease use the attribute \"notation_precedence\" to give \"$\" another precedence"]);
val _ = check "h is read at 75"
  (at_75 thy3 andalso
   reads (Proof_Context.init_global thy3) ("(P::bool) $ n ^ 2", "h P (n ^ 2)"));
val _ = prints (Proof_Context.init_global thy3) ("P $ n ^ k", "h P (n ^ k)");

(*a removal and a notation do not change it*)
val _ = check "the precedence stays when constants come and go"
  (at_75 (theory thy3 "no_notation f (infixl \<open>$\<close> 90) notation f (infixl \<open>$\<close> 75)"));
\<close>


section \<open>A symbol that is not displaced\<close>

ML \<open>
(*with one constant: displaced by the line*)
val thy4 = theory thy0 "notation f (infixl \<open>$\<close> 90)";
val _ = check "one constant" (is_none (Concept_Notation.registration thy4 dollar));
val (thy5, ws5) = run thy4 "declare [[notation_precedence infixl \"$\" 75]]";
val _ = check "displaced by the line"
  (null ws5 andalso constants thy5 dollar = SOME ([f], []) andalso
   in_force thy5 dollar = "infixl \<open>$\<close> 75" andalso
   null (productions_of (Sign.syntax_of thy5) f) andalso
   reads (Proof_Context.init_global thy5) ("(x::nat) $ n ^ 2", "f x (n ^ 2)"));

(*the first line of the error: Isabelle adds the command*)
fun refused name text expected =
  let val msg = first_line (message (fn () => run thy0 text)) in
    check (name ^ ", got: " ^ the_default "(none)" msg) (msg = SOME expected)
  end;
val _ = refused "no constant" "declare [[notation_precedence infixl \"\<boxtimes>\" 70]]"
  "The notation \"\<boxtimes>\" (line 1) is not declared for any constant";
val _ = refused "no constant, a notation that is no infix"
  "declare [[notation_precedence (\"\<llangle>_, _\<rrangle>\")]]"
  "The notation \"\<llangle>_, _\<rrangle>\" (line 1) is not declared for any constant";
val _ = refused "a constant of Pure" "declare [[notation_precedence infix \"\<equiv>\" 50]]"
  "The precedence of the notation \"\<equiv>\" (line 1) cannot be set: the notation is reserved";
val _ = refused "a syntax constant" "declare [[notation_precedence infixl \"\<circledcirc>\" 75]]"
  "The precedence of the notation \"\<circledcirc>\" (line 1) cannot be set: the notation is reserved";
\<close>


section \<open>A symbol that a concept asked for\<close>

concept 'a amg = tim :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<odot>\<close> 70)
  + assumes amg_triv: "True"

consts p :: "nat \<Rightarrow> nat \<Rightarrow> nat"
notation p (infixl \<open>\<odot>\<close> 70)

ML \<open>
val odot = "_infix_odot";
val thy6 = theory \<^theory> "declare [[notation_precedence infixr \"\<odot>\" 65]]";
val _ = check "the precedence of a concept's symbol"
  (in_force thy6 odot = "infixr \<open>\<odot>\<close> 65" andalso own_infixes (Sign.syntax_of thy6) odot = 1 andalso
   #asked (the (Concept_Notation.registration thy6 odot)));
val _ = check "outside the block"
  (reads (Proof_Context.init_global thy6) ("(k::nat) \<odot> m * n", "p k (m * n)"));
val _ = check "in the block"
  (reads (Toplevel.context_of (#1 (run_state thy6 "context amg begin")))
    ("(x::'a) \<odot> y \<odot> z", "amg.tim \<S> (x::'a) (amg.tim \<S> y z)"));
\<close>


section \<open>Merges, blocks and the option\<close>

ML \<open>
(*2.5 (a): the first import's is in force, with the warning at the theory line*)
val base = Theory.end_theory thy1;
val left = finished "Left" [base] "declare [[notation_precedence infixl \"$\" 75]]";
val right = finished "Right" [base] "declare [[notation_precedence infixr \"$\" 80]]";
val _ =
  [([left, right], "infixl \<open>$\<close> 75", "infixr \<open>$\<close> 80", "Right"),
   ([right, left], "infixr \<open>$\<close> 80", "infixl \<open>$\<close> 75", "Left")]
  |> List.app (fn (imports, annotation, ignored, theory_name) =>
    let val (thy', ws) = begin "Merged" imports in
      check "the first import's precedence"
        (in_force thy' dollar = annotation andalso own_infixes (Sign.syntax_of thy') dollar = 1);
      check ("the warning of the merge, got " ^ commas_quote ws)
        (ws =
          ["The mixfix syntax of \"$\" is already specified as " ^ annotation ^
            ", and the incompatible specification " ^ quote ignored ^ " of theory " ^
            quote theory_name ^ " is ignored" ^
            "\nPlease use the attribute \"notation_precedence\" to give \"$\" another precedence"]);
      (*a precedence that neither import has*)
      check "the attribute said again"
        (let val thy'' = theory thy' "declare [[notation_precedence infixl \"$\" 60]]" in
          in_force thy'' dollar = "infixl \<open>$\<close> 60" andalso
          own_infixes (Sign.syntax_of thy'') dollar = 1 andalso
          reads (Proof_Context.init_global thy'') ("(x::nat) $ m * n", "f x (m * n)")
        end)
    end);

(*it acts at theory level, also in a block whose target is the theory*)
val (st, ws) = run_state thy1
  "context begin declare [[notation_precedence infixl \"$\" 75]]";
val _ = check "inside context begin"
  (null ws andalso at_75 (Toplevel.theory_of st) andalso
   reads (Toplevel.context_of st) ("(x::nat) $ n ^ 2", "f x (n ^ 2)"));
val _ = check "after the block" (at_75 (Toplevel.theory_of (commands thy1 "end" st)));

(*A declaration of a locale body is applied to the theory for each registration that the locale
  has: none before it is interpreted at theory level; a class has one from the start.*)
val (st', ws') = run_state thy1
  "locale L begin declare [[notation_precedence infixl \"$\" 75]]";
fun at_90 thy ctxt =
  in_force thy dollar = "infixl \<open>$\<close> 90" andalso reads ctxt ("(x::nat) $ n ^ 2", "(f x n) ^ 2");
val _ = check "no effect in the body of a locale without an interpretation"
  (null ws' andalso at_90 (Toplevel.theory_of st') (Toplevel.context_of st'));
val thy7 = Toplevel.theory_of (commands thy1 "end" st');
val _ = check "nor after it" (at_90 thy7 (Proof_Context.init_global thy7));
val _ = check "where the locale is interpreted at theory level"
  (at_75 (theory thy7 "interpretation l: L ."));
val (st'', ws'') = run_state thy1
  "class cls = fixes el :: 'a begin declare [[notation_precedence infixl \"$\" 75]]";
val _ = check ("in a class body, got " ^ commas_quote ws'')
  (null ws'' andalso at_75 (Toplevel.theory_of st''));
val _ = check "after the class body" (at_75 (Toplevel.theory_of (commands thy1 "end" st'')));

(*whatever the option says*)
val _ = check "with the option off"
  (at_75 (theory thy1
    "declare [[overloaded_syntax = false]] declare [[notation_precedence infixl \"$\" 75]]"));
\<close>

end
