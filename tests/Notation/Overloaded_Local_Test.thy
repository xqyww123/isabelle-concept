theory Overloaded_Local_Test
  imports Concept.Concept
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md): notation that
  exists only in a local context (2.6, test 13), and sections of infixes (2.3, test 14).  Commands
  run on values of theories (\<open>Overloaded_Syntax_Test\<close>).  Every failed check fails the build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

consts
  c :: "bool \<Rightarrow> bool \<Rightarrow> bool"
  d :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  g :: "int \<Rightarrow> int \<Rightarrow> int"

(*\<times> is displaced with Times and c, \<otimes> with f and g; d is on neither*)
notation c (infixr \<open>\<times>\<close> 80)
notation f (infixl \<open>\<otimes>\<close> 70)
notation g (infixl \<open>\<otimes>\<close> 70)

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Overloaded_Local_Test";
val thy = \<^theory>;
val times = \<^const_abbrev>\<open>Product_Type.Times\<close>;
val [c, d, f, g] =
  [\<^const_name>\<open>c\<close>, \<^const_name>\<open>d\<close>, \<^const_name>\<open>f\<close>, \<^const_name>\<open>g\<close>];
fun registration thy = Concept_Notation.registration thy "_infix_times";
val _ = check "the symbols are displaced"
  (constants thy "_infix_times" = SOME (sort_strings [times, c], []) andalso
   constants thy "_infix_otimes" = SOME ([f, g], []));
(*the grammar of a context has the production of a constant; the registry of its theory is the
  one before*)
fun only_local st a =
  not (null (productions_of (Proof_Context.syntax_of (Toplevel.context_of st)) a)) andalso
  registration (Toplevel.theory_of st) = registration thy andalso
  null (productions_of (Sign.syntax_of (Toplevel.theory_of st)) a);
\<close>


section \<open>A constant that is not on the symbol (2.6)\<close>

ML \<open>
val notation_d = "notation d (infixr \<open>\<times>\<close> 80)";
val (st1, ws1) = run_state thy ("locale L begin " ^ notation_d);
val _ = check "a notation in a locale body" (null ws1 andalso only_local st1 d);
val ctxt1 = Toplevel.context_of st1;
val _ = check "read beside the symbol, with Isabelle's warning"
  (ambiguous ctxt1 "(m::nat) \<times> n" andalso
   #1 (Thread_Messages.warnings (fn () => Syntax.read_term ctxt1 "(m::nat) \<times> n")) aconv
     Syntax.read_term ctxt1 "d m n");
(*2.6: without types the symbol's tree is refused, and the local one is read*)
val (t, ws) = Thread_Messages.warnings (fn () => Syntax.read_term ctxt1 "m \<times> n");
val _ = check ("untyped, got " ^ commas_quote ws)
  (t aconv Syntax.read_term ctxt1 "d m n" andalso
   exists (String.isPrefix "Ambiguous input") ws);
val _ = check "the constants of the symbol are read by type there, as the only tree that checks"
  (#1 (Thread_Messages.warnings (fn () => Syntax.read_term ctxt1 "(P::bool) \<times> Q")) aconv
    Syntax.read_term ctxt1 "c P Q");

(*A declaration of a locale body is applied to the theory for each registration that the locale
  has: none for L above; a class has one from the start, so a notation of a global constant in its
  body is taken at theory level.*)
val (stc, wsc) = run_state thy ("class cls = fixes el :: 'a begin " ^ notation_d);
val _ = check ("a notation in a class body: no message, got " ^ commas_quote wsc) (null wsc);
val _ = [("in the class body", stc), ("after it", commands thy "end" stc)]
  |> List.app (fn (name, st) =>
    check (name ^ ", the constant is on the symbol")
      (constants (Toplevel.theory_of st) "_infix_times" =
        SOME (sort_strings [times, c, d], []) andalso
       null (productions_of (Proof_Context.syntax_of (Toplevel.context_of st)) d) andalso
       reads (Toplevel.context_of st) ("(m::nat) \<times> n", "d m n")));

val (st2, _) = run_state thy "lemma True proof - write d (infixr \<open>\<times>\<close> 80)";
val _ = check "write" (only_local st2 d);

(*a print-only mode is not looked at, nor does it make a production*)
val (thy3, ws3) = run thy "notation (output) d (infixr \<open>\<times>\<close> 80)";
val _ = check "a print-only mode"
  (null ws3 andalso registration thy3 = registration thy andalso
   Concept_Notation.recorded thy3 "_infix_times" =
     Concept_Notation.recorded thy "_infix_times" andalso
   null (productions_of (Sign.syntax_of thy3) d));
\<close>


section \<open>A constant that is on the symbol (2.6)\<close>

ML \<open>
(*it adds no production, and its precedence is ignored without a message*)
val (st4, ws4) = run_state thy "locale L begin notation c (infixr \<open>\<times>\<close> 50)";
val thy5 = Toplevel.theory_of (commands thy "end" st4);
val (st5, ws5) = run_state thy5 "context L begin";
val (st6, ws6) = run_state (child "C" thy5) "context L begin";
val _ = [("in the body", st4, ws4), ("opened again", st5, ws5), ("in a child", st6, ws6)]
  |> List.app (fn (name, st, ws) =>
    (check (name ^ ": nothing is printed, got " ^ commas_quote ws) (null ws);
     check (name ^ ": no production")
      (null (productions_of (Proof_Context.syntax_of (Toplevel.context_of st)) c));
     check (name ^ ": one parse tree, by the precedence in force")
      (reads (Toplevel.context_of st) ("(P::bool) \<times> Q = R", "(c P Q) = R"));
     (*2.8: it prints through the symbol, by the precedence in force*)
     prints (Toplevel.context_of st) ("P \<times> Q = R", "(c P Q) = R")));

(*a local removal does not take the constant off the symbol: an untyped occurrence is refused*)
val (st7, _) = run_state thy "context includes no set_product_syntax begin";
val msg = message (fn () => Syntax.read_term (Toplevel.context_of st7) "a \<times> b = c'");
val _ = check ("a local removal, got " ^ the_default "(none)" msg)
  (case msg of SOME s => String.isPrefix "Ambiguous notation \"\<times>\"" s | NONE => false);
val _ = check "typed, it reads as before"
  (reads (Toplevel.context_of st7)
    ("(A::'a set) \<times> (B::'b set)", "Product_Type.Times (A::'a set) (B::'b set)"));
\<close>


section \<open>Sections of infixes (2.3, 5; test 14)\<close>

ML \<open>
val ctxt = \<^context>;
val _ = check "the section of a displaced constant"
  (reads ctxt ("foldr (\<otimes>) (xs::nat list) e", "foldr f xs e") andalso
   reads ctxt ("foldr (\<otimes>) (xs::int list) e", "foldr g xs e"));

(*beside a local infix of the same delimiter: the symbol has the section as one delimiter too*)
val (st8, _) = run_state thy
  "locale M = fixes h :: \"bool \<Rightarrow> bool \<Rightarrow> bool\" (infixl \<open>\<otimes>\<close> 70) begin";
val ctxt8 = Toplevel.context_of st8;
fun read_quietly s = #1 (Thread_Messages.warnings (fn () => Syntax.read_term ctxt8 s));
val _ = check "beside a local infix, at each type"
  (read_quietly "foldr (\<otimes>) (xs::nat list) e" aconv read_quietly "foldr f xs e" andalso
   read_quietly "foldr (\<otimes>) (xs::bool list) e" aconv read_quietly "foldr h xs e");

(*a section declared apart, before the infix: it leaves with it*)
val _ =
  [("in one command", "notation d (\<open>'(\<otimes>')\<close>) and d (infixl \<open>\<otimes>\<close> 70)"),
   ("in two commands", "notation d (\<open>'(\<otimes>')\<close>) notation d (infixl \<open>\<otimes>\<close> 70)")]
  |> List.app (fn (name, text) =>
    let val (thy', ws) = run thy text in
      check ("a section declared apart, " ^ name ^ ", got " ^ commas_quote ws) (null ws);
      check ("no production of its constant, " ^ name)
        (constants thy' "_infix_otimes" = SOME (sort_strings [d, f, g], []) andalso
         null (productions_of (Sign.syntax_of thy') d))
    end);
\<close>

end
