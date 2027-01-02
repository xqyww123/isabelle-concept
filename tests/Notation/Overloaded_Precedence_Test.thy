theory Overloaded_Precedence_Test
  imports Overloaded_Lib_A Overloaded_Lib_B
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md): constants
  that give one symbol different precedences are read by the production that came first, with the
  warning of design D 12.5 (tests 4, 6 and 17).  Commands run on values of theories, and the
  merges in both orders are theories begun in ML (\<open>Overloaded_Syntax_Test\<close>).  Every failed check
  fails the build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Overloaded_Precedence_Test";
val thy = \<^theory>;
val lib = Context.get_theory {long = false} thy;
val concept = lib "Concept";
val lib_A = lib "Overloaded_Lib_A";
val lib_B = lib "Overloaded_Lib_B";
val la = \<^const_name>\<open>la\<close>;
val lb = \<^const_name>\<open>lb\<close>;
val dollar = "_infix_dollar";

(*the one warning of two precedences at a merge, and on a command, with its last line*)
fun attribute_line symbol =
  "\nPlease use the attribute \"notation_precedence\" to give " ^ quote symbol ^
    " another precedence";
fun merge_warning symbol in_force ignored theory =
  "The mixfix syntax of " ^ quote symbol ^ " is already specified as " ^ in_force ^
    ", and the incompatible specification " ^ quote ignored ^ " of theory " ^ quote theory ^
    " is ignored" ^ attribute_line symbol;
fun declaration_warning symbol in_force by ignored const =
  "The mixfix syntax of " ^ quote symbol ^ " is already specified as " ^ in_force ^ by ^
    ", and the incompatible specification " ^ quote ignored ^ " in the notation of " ^ quote const ^
    " is ignored" ^ attribute_line symbol;
\<close>


section \<open>Two imports, in both orders (2.5 (b))\<close>

ML \<open>
val _ = check "in each library the symbol is recorded and not displaced"
  (targets lib_A dollar = [la] andalso targets lib_B dollar = [lb] andalso
   is_none (Concept_Notation.registration lib_A dollar) andalso
   is_none (Concept_Notation.registration lib_B dollar));

(*a theory on the two libraries in some order: the record, the annotation in force, how the
  precedence reads, the warning*)
fun merged name imports record annotation power_first warning =
  let
    val (thy', ws) = begin name imports;
    val ctxt = Proof_Context.init_global thy';
    val syn = Sign.syntax_of thy';
  in
    check (name ^ ": the record") (targets thy' dollar = record);
    check (name ^ ": both constants") (constants thy' dollar = SOME (sort_strings [la, lb], []));
    check (name ^ ": in force, got " ^ in_force thy' dollar) (in_force thy' dollar = annotation);
    check (name ^ ": no production of the constants")
      (null (productions_of syn la) andalso null (productions_of syn lb));
    check (name ^ ": one production") (own_infixes syn dollar = 1);
    check (name ^ ": a $ b $ c")
      (reads ctxt ("(a::nat) $ b $ c", "la (la a b) c") andalso
       reads ctxt ("(i::int) $ b $ c", "lb (lb i b) c"));
    check (name ^ ": x $ n ^ 2")
      (if power_first then
        reads ctxt ("(x::nat) $ n ^ 2", "la x (n ^ 2)") andalso
        reads ctxt ("(i::int) $ n ^ 2", "lb i (n ^ 2)")
       else
        reads ctxt ("(x::nat) $ n ^ 2", "(la x n) ^ 2") andalso
        reads ctxt ("(i::int) $ n ^ 2", "(lb i n) ^ 2"));
    check (name ^ ": the warning at the theory line, got " ^ commas_quote ws) (ws = [warning])
  end;

val _ = merged "U" [lib_A, lib_B] [lb, la] "infixl \<open>$\<close> 90" false
  (merge_warning "$" "infixl \<open>$\<close> 90" "infixl \<open>$\<close> 75" "Concept_Notation_Test.Overloaded_Lib_B");
val _ = merged "U'" [lib_B, lib_A] [la, lb] "infixl \<open>$\<close> 75" true
  (merge_warning "$" "infixl \<open>$\<close> 75" "infixl \<open>$\<close> 90" "Concept_Notation_Test.Overloaded_Lib_A");

(*this theory is such a merge itself*)
val _ = check "this theory"
  (in_force thy dollar = "infixl \<open>$\<close> 90" andalso reads \<^context> ("(i::int) $ n ^ 2", "(lb i n) ^ 2"));
\<close>


section \<open>In one theory (2.3, 2.4)\<close>

ML \<open>
val base = finished "Base" [concept]
  "consts f :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" \
  \consts g :: \"int \<Rightarrow> nat \<Rightarrow> int\" consts h :: \"bool \<Rightarrow> nat \<Rightarrow> bool\"";
val f = "Base.f"; val g = "Base.g"; val h = "Base.h";
val thy0 = #1 (begin "T" [base]);
val thy1 = theory thy0 "notation f (infixl \<open>$\<close> 90)";
fun at_90 thy' =
  let val ctxt = Proof_Context.init_global thy' in
    in_force thy' dollar = "infixl \<open>$\<close> 90" andalso
    reads ctxt ("(x::nat) $ n ^ 2", "(f x n) ^ 2") andalso
    reads ctxt ("(i::int) $ n ^ 2", "(g i n) ^ 2")
  end;

val warning_g = declaration_warning "$" "infixl \<open>$\<close> 90" " by \"f\"" "infixl \<open>$\<close> 75" "g";
val (thy2, ws2) = run thy1 "notation g (infixl \<open>$\<close> 75)";
val _ = check ("the warning of the notation, got " ^ commas_quote ws2) (ws2 = [warning_g]);
val _ = check "g is read at 90" (at_90 thy2);
val _ = check "the same in a child" (at_90 (child "C" thy2));

val (thy2', ws2') = run thy1
  "definition g2 :: \"int \<Rightarrow> nat \<Rightarrow> int\" (infixl \<open>$\<close> 75) where \"g2 i n = i\"";
val _ = check ("the warning of the definition, got " ^ commas_quote ws2')
  (ws2' = [declaration_warning "$" "infixl \<open>$\<close> 90" " by \"f\"" "infixl \<open>$\<close> 75" "g2"]);
val _ = check "the constant defined is read at 90"
  (reads (Proof_Context.init_global thy2') ("(i::int) $ n ^ 2", "(g2 i n) ^ 2"));

(*a constant on the symbol declared again: the warning, and no production*)
val (thy3, ws3) = run thy2 "notation f (infixr \<open>$\<close> 80)";
val _ = check ("a constant declared again, got " ^ commas_quote ws3)
  (ws3 = [declaration_warning "$" "infixl \<open>$\<close> 90" " by \"f\"" "infixr \<open>$\<close> 80" "f"]);
val _ = check "declared again, it is read as before"
  (at_90 thy3 andalso null (productions_of (Sign.syntax_of thy3) f));
(*only the layout differs: no warning (design D 2.7)*)
val (_, ws3') = run thy1 "notation g (\<open>_ $ _\<close> [90, 91] 90)";
val _ = check "another layout gives no warning" (null ws3');

(*untyped, with both constants on the symbol: refused (design D 12.2)*)
val _ = check "an untyped occurrence is refused"
  (case message (fn () => Syntax.read_term (Proof_Context.init_global thy2) "x $ n") of
    SOME msg => String.isPrefix "Ambiguous notation \"$\"" msg
  | NONE => false);
\<close>

text \<open>An ASCII form of HOL: \<open>|\<close> of \<open>disj\<close>, \<open>infixr 30\<close> (section 8, cost 3).\<close>

ML \<open>
val (thy4, ws4) = run thy0
  "consts par :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" notation par (infixl \<open>|\<close> 70)";
val _ = check ("the warning for par, got " ^ commas_quote ws4)
  (ws4 = [declaration_warning "|" "infixr \<open>|\<close> 30" " by \"disj\"" "infixl \<open>|\<close> 70" "par"]);
val ctxt4 = Proof_Context.init_global thy4;
val _ = check "par is read at infixr 30"
  (reads ctxt4 ("(a::nat) | b | c", "par a (par b c)") andalso
   reads ctxt4 ("(a::nat) | b + c", "par a (b + c)"));
val _ = check "disj by its ASCII form" (reads ctxt4 ("P | Q | (R::bool)", "P \<or> Q \<or> R"));
\<close>


section \<open>The paragraph for untyped operands (design D 12.2; test 17)\<close>

ML \<open>
val thy5 = theory thy0
  "consts k :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" consts l :: \"int \<Rightarrow> int \<Rightarrow> int\" \
  \notation k (infixl \<open>\<otimes>\<close> 70) notation l (infixl \<open>\<otimes>\<close> 70)";
val untyped = message (fn () => Syntax.read_term (Proof_Context.init_global thy5) "x \<otimes> y");
val _ = check ("the paragraph, got " ^ the_default "(none)" untyped)
  (untyped = SOME (cat_lines
    ["Ambiguous notation \"\<otimes>\"",
     "Candidates:",
     "  l  : int \<Rightarrow> int \<Rightarrow> int    (without a structure)",
     "  k  : nat \<Rightarrow> nat \<Rightarrow> nat    (without a structure)",
     "Please annotate an operand with its type"]));
\<close>


section \<open>The production in force (2.5; test 6)\<close>

ML \<open>
val otimes = "_infix_otimes";
(*three constants of a parent without overloaded syntax, h first: a symbol first displaced at the
  merge*)
val stock = finished "Stock" [lib "Main"]
  "consts h :: \"bool \<Rightarrow> bool \<Rightarrow> bool\" f1 :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" \
  \  f2 :: \"nat set \<Rightarrow> nat set \<Rightarrow> nat set\" \
  \  g1 :: \"int \<Rightarrow> int \<Rightarrow> int\" g2 :: \"int set \<Rightarrow> int set \<Rightarrow> int set\"";
val declared = finished "Declared" [stock]
  "notation h (infixl \<open>\<otimes>\<close> 60) notation f1 (infixl \<open>\<otimes>\<close> 70) notation g1 (infixl \<open>\<otimes>\<close> 65)";
val (thy6, ws6) = begin "V" [concept, declared];
val _ = check "the earliest production is in force"
  (in_force thy6 otimes = "infixl \<open>\<otimes>\<close> 60" andalso
   constants thy6 otimes = SOME (["Stock.f1", "Stock.g1", "Stock.h"], []) andalso
   targets thy6 otimes = ["Stock.g1", "Stock.f1", "Stock.h"]);
val _ = check ("the warning names the two others, got " ^ commas_quote ws6)
  (ws6 = [cat_lines
    ["The mixfix syntax of the following symbols is already specified, and the incompatible specifications are ignored:",
     "  \"\<otimes>\"    infixl \<open>\<otimes>\<close> 60   ignored: infixl \<open>\<otimes>\<close> 65 of theory \"Declared\"",
     "  \"\<otimes>\"    infixl \<open>\<otimes>\<close> 60   ignored: infixl \<open>\<otimes>\<close> 70 of theory \"Declared\"",
     "Please use the attribute \"notation_precedence\" to give a symbol another precedence"]]);

(*A rebuild reads the order of the declarations off the grammar, which has the productions of one
  command in the order of their declaration in front of the others, and does not keep where a
  command ends: of one command the last counts as the earliest.  In a theory with the record the
  first is the earliest.*)
val one_command = "notation f1 (infixl \<open>\<otimes>\<close> 70) and g1 (infixr \<open>\<otimes>\<close> 65)";
val (thy7, ws7) = begin "V1" [concept, finished "Together" [stock] one_command];
val _ = check ("one command, in a parent without overloaded syntax, got " ^ commas_quote ws7)
  (in_force thy7 otimes = "infixr \<open>\<otimes>\<close> 65" andalso
   ws7 = [merge_warning "\<otimes>" "infixr \<open>\<otimes>\<close> 65" "infixl \<open>\<otimes>\<close> 70" "Together"]);
val (thy8, ws8) = run (#1 (begin "V2" [concept, stock])) one_command;
val _ = check ("one command, in a theory with overloaded syntax, got " ^ commas_quote ws8)
  (in_force thy8 otimes = "infixl \<open>\<otimes>\<close> 70" andalso
   ws8 =
    [declaration_warning "\<otimes>" "infixl \<open>\<otimes>\<close> 70" " by \"f1\"" "infixr \<open>\<otimes>\<close> 65"
      "g1"]);

(*displaced in both parents (2.5 (a))*)
val left = finished "Left" [concept, stock]
  "notation f1 (infixl \<open>\<otimes>\<close> 70) notation f2 (infixl \<open>\<otimes>\<close> 70)";
val right = finished "Right" [concept, stock]
  "notation g1 (infixr \<open>\<otimes>\<close> 65) notation g2 (infixr \<open>\<otimes>\<close> 65)";
val four = ["Stock.f1", "Stock.f2", "Stock.g1", "Stock.g2"];
fun both name imports annotation warnings =
  let
    val (thy', ws) = begin name imports;
    val syn = Sign.syntax_of thy';
  in
    check (name ^ ": the four constants") (constants thy' otimes = SOME (four, []));
    check (name ^ ": in force") (in_force thy' otimes = annotation);
    check (name ^ ": one production") (own_infixes syn otimes = 1);
    check (name ^ ": no production of the four") (forall (null o productions_of syn) four);
    check (name ^ ": the warning, got " ^ commas_quote ws) (ws = warnings);
    Proof_Context.init_global thy'
  end;
val left_ctxt = both "W" [left, right] "infixl \<open>\<otimes>\<close> 70"
  [merge_warning "\<otimes>" "infixl \<open>\<otimes>\<close> 70" "infixr \<open>\<otimes>\<close> 65" "Right"];
val _ = check "W: infixl"
  (reads left_ctxt ("(a::nat) \<otimes> b \<otimes> c", "f1 (f1 a b) c") andalso
   reads left_ctxt ("(i::int) \<otimes> j \<otimes> k", "g1 (g1 i j) k"));
val right_ctxt = both "W'" [right, left] "infixr \<open>\<otimes>\<close> 65"
  [merge_warning "\<otimes>" "infixr \<open>\<otimes>\<close> 65" "infixl \<open>\<otimes>\<close> 70" "Left"];
val _ = check "W': infixr"
  (reads right_ctxt ("(a::nat) \<otimes> b \<otimes> c", "f1 a (f1 b c)") andalso
   reads right_ctxt ("(i::int) \<otimes> j \<otimes> k", "g1 i (g1 j k)"));
(*a third import without overloaded syntax brings a production of g1 back: a row for the
  precedence in force in Right, and one for the production that Again has in its grammar*)
val again = finished "Again" [stock] "notation g1 (infixr \<open>\<otimes>\<close> 65)";
val _ = [("W1", [left, right, again]), ("W2", [left, again, right])]
  |> List.app (fn (name, imports) =>
    (both name imports "infixl \<open>\<otimes>\<close> 70"
      [cat_lines
        ["The mixfix syntax of the following symbols is already specified, and the incompatible specifications are ignored:",
         "  \"\<otimes>\"    infixl \<open>\<otimes>\<close> 70   ignored: infixr \<open>\<otimes>\<close> 65 of theory \"Right\"",
         "  \"\<otimes>\"    infixl \<open>\<otimes>\<close> 70   ignored: infixr \<open>\<otimes>\<close> 65 of theory \"Again\"",
         "Please use the attribute \"notation_precedence\" to give a symbol another precedence"]]; ()));
(*the import that displaces the production, and that reads \<otimes> by the precedence in force, is not
  named, but the one that has it in its grammar*)
val displacing = finished "Displacing" [left, again] "notation g2 (infixr \<open>\<otimes>\<close> 65)";
val above_again = finished "Above_Again" [again] "";
val _ = both "W3" [displacing, above_again] "infixl \<open>\<otimes>\<close> 70"
  [merge_warning "\<otimes>" "infixl \<open>\<otimes>\<close> 70" "infixr \<open>\<otimes>\<close> 65" "Above_Again"];

(*displaced in one parent, only recorded in the other: the displaced parent's, in both orders*)
val only_recorded = finished "Recorded" [concept, stock] "notation h (infixl \<open>\<otimes>\<close> 60)";
val _ = [[left, only_recorded], [only_recorded, left]] |> List.app (fn imports =>
  let val (thy', ws) = begin "X" imports in
    check "the displaced parent's production"
      (in_force thy' otimes = "infixl \<open>\<otimes>\<close> 70" andalso
       constants thy' otimes = SOME (["Stock.f1", "Stock.f2", "Stock.h"], []));
    check ("its warning, got " ^ commas_quote ws)
      (ws = [merge_warning "\<otimes>" "infixl \<open>\<otimes>\<close> 70" "infixl \<open>\<otimes>\<close> 60" "Recorded"])
  end);
\<close>

end
