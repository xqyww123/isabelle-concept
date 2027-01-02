theory Overloaded_Removal_Test
  imports Concept.Concept
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md, 2.4): removals
  of notation at theory level (test 8).  Commands run on values of theories
  (\<open>Overloaded_Syntax_Test\<close>).  Every failed check fails the build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

consts
  f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  g :: "int \<Rightarrow> nat \<Rightarrow> int"
  h :: "bool \<Rightarrow> bool \<Rightarrow> bool"

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Overloaded_Removal_Test";
val thy0 = \<^theory>;
val [f, g, h] = [\<^const_name>\<open>f\<close>, \<^const_name>\<open>g\<close>, \<^const_name>\<open>h\<close>];
val otimes = "_infix_otimes";
val dollar = "_infix_dollar";
fun refused ctxt s = is_some (message (fn () => Syntax.read_term ctxt s));
\<close>


section \<open>One constant leaves\<close>

ML \<open>
val thy1 = theory thy0 "notation f (infixl \<open>\<otimes>\<close> 70) notation g (infixl \<open>\<otimes>\<close> 70)";
val _ = check "both are on the symbol" (constants thy1 otimes = SOME ([f, g], []));

(*2.4: a constant without a production in the record leaves; the symbol stays displaced*)
val (thy2, ws2) = run thy1 "no_notation f (infixl \<open>\<otimes>\<close> 70)";
val ctxt2 = Proof_Context.init_global thy2;
val _ = check "no message at a removal" (null ws2);
val _ = check "f has left, the symbol stays displaced"
  (constants thy2 otimes = SOME ([g], []) andalso targets thy2 otimes = [g] andalso
   own_infixes (Sign.syntax_of thy2) otimes = 1 andalso
   null (productions_of (Sign.syntax_of thy2) g));
val _ = check "f is no candidate" (refused ctxt2 "(x::nat) \<otimes> y");
val _ = check "g is read" (reads ctxt2 ("(i::int) \<otimes> n", "g i n"));

(*2.4: a removal that removes no production, and one in a mode that only prints*)
val _ =
  ["no_notation f (infixl \<open>\<otimes>\<close> 65)", "no_notation (output) f (infixl \<open>\<otimes>\<close> 70)"]
  |> List.app (fn text =>
    let val (thy', ws) = run thy1 text in
      check (text ^ ": nothing changes")
        (null ws andalso constants thy' otimes = SOME ([f, g], []) andalso
         Concept_Notation.recorded thy' otimes = Concept_Notation.recorded thy1 otimes andalso
         reads (Proof_Context.init_global thy') ("(x::nat) \<otimes> y", "f x y"))
    end);

(*2.4: a constant that a merge put on the symbol leaves by its own annotation*)
val base = Theory.end_theory thy0;
val left = finished "Left" [base] "notation f (infixl \<open>$\<close> 90)";
val right = finished "Right" [base] "notation g (infixl \<open>$\<close> 75)";
val merged = #1 (begin "Merged" [left, right]);
val _ = check "both, by the merge" (constants merged dollar = SOME ([f, g], []));
val thy3 = theory merged "no_notation g (infixl \<open>$\<close> 75)";
val _ = check "g has left"
  (constants thy3 dollar = SOME ([f], []) andalso in_force thy3 dollar = "infixl \<open>$\<close> 90");
\<close>


section \<open>No constant is left (2.4)\<close>

ML \<open>
val (thy4, ws4) =
  run thy1 "no_notation f (infixl \<open>\<otimes>\<close> 70) no_notation g (infixl \<open>\<otimes>\<close> 70)";
val _ = check "the symbol is freed"
  (null ws4 andalso is_none (Concept_Notation.registration thy4 otimes) andalso
   null (targets thy4 otimes));
val _ = check "no production, and \<otimes> is no keyword"
  (own_infixes (Sign.syntax_of thy4) otimes = 0 andalso
   not (Syntax.is_keyword (Sign.syntax_of thy4) "\<otimes>"));
val _ = check "both in one command"
  (is_none (Concept_Notation.registration
    (theory thy1 "no_notation f (infixl \<open>\<otimes>\<close> 70) and g (infixl \<open>\<otimes>\<close> 70)") otimes));

(*the symbol is as any other: one parse tree and no message, here and in a child*)
val (thy5, ws5) = run thy4 "notation h (infixr \<open>\<otimes>\<close> 65)";
val _ = check "h gets it with its own annotation"
  (null ws5 andalso is_none (Concept_Notation.registration thy5 otimes));
val _ = [thy5, child "C" thy5] |> List.app (fn thy' =>
  check "P \<otimes> Q \<otimes> R"
    (reads (Proof_Context.init_global thy') ("P \<otimes> Q \<otimes> R", "h P (h Q R)")));

val (st, ws6) = run_state thy4
  "locale L = fixes m :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" (infix \<open>\<otimes>\<close> 60) begin";
val _ = check ("a locale with it, got " ^ commas_quote ws6) (null ws6);
val _ = check "its variable" (reads (Toplevel.context_of st) ("x \<otimes> y", "m x y"));
val thy6 = child "D" (Toplevel.theory_of (commands thy4 "end" st));
val _ = check "its variable, in a child"
  (reads (Toplevel.context_of (#1 (run_state thy6 "context L begin"))) ("x \<otimes> y", "m x y"));

(*2.4: a symbol that a package asked for stays displaced without a constant*)
val asked = thy0
  |> Concept_Notation.register_template (Proof_Context.init_global thy0)
      {name = "op", typ = \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>,
       mixfix = Infixl (Input.string "\<otimes>", 70, Position.no_range)} |> #2;
val thy7 = theory asked
  "notation f (infixl \<open>\<otimes>\<close> 70) no_notation f (infixl \<open>\<otimes>\<close> 70)";
val _ = check "a symbol that a package asked for"
  (constants thy7 otimes = SOME ([], []) andalso own_infixes (Sign.syntax_of thy7) otimes = 1);
\<close>


section \<open>The precedence stays (2.3)\<close>

ML \<open>
val thy8 = theory thy0 "notation f (infixl \<open>$\<close> 90) notation g (infixl \<open>$\<close> 75)";
val thy9 = theory thy8 "no_notation f (infixl \<open>$\<close> 90)";
val _ = check "90 stays in force without f"
  (in_force thy9 dollar = "infixl \<open>$\<close> 90" andalso
   reads (Proof_Context.init_global thy9) ("(i::int) $ n ^ 2", "(g i n) ^ 2"));
val (thy10, ws10) = run thy9 "notation f (infixl \<open>$\<close> 75)";
val _ = check ("the warning for f, got " ^ commas_quote ws10)
  (ws10 =
    ["The mixfix syntax of \"$\" is already specified as infixl \<open>$\<close> 90 by \"f\", and the incompatible specification \"infixl \<open>$\<close> 75\" in the notation of \"f\" is ignored" ^
      "\nPlease use the attribute \"notation_precedence\" to give \"$\" another precedence"]);
val _ = check "f joins and is read at 90"
  (constants thy10 dollar = SOME ([f, g], []) andalso
   reads (Proof_Context.init_global thy10) ("(x::nat) $ n ^ 2", "(f x n) ^ 2"));
\<close>

end
