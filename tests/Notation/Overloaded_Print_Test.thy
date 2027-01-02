theory Overloaded_Print_Test
  imports Concept.Concept
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md, 2.8): an
  original constant prints in the notation that Isabelle would use for it: through the symbol,
  where that notation is on a displaced symbol that the constant is on, else by Isabelle (test
  11).  For this the formats of a displaced constant stay in the print tables (2.4, 2.6).
  Commands run on values of theories (\<open>Overloaded_Syntax_Test\<close>).  Every failed check fails the
  build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

consts
  f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  g :: "int \<Rightarrow> int \<Rightarrow> int"
  h :: "bool \<Rightarrow> bool \<Rightarrow> bool"
  gen :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  mem :: "nat \<Rightarrow> int \<Rightarrow> bool"
  pow :: "nat \<Rightarrow> int \<Rightarrow> int"
  neg :: "nat \<Rightarrow> nat"

bundle otimes_syntax
begin
notation f (infixl \<open>\<otimes>\<close> 70) and g (infixl \<open>\<otimes>\<close> 70)
end

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Overloaded_Print_Test";
val thy0 = \<^theory>;
val base = Theory.end_theory thy0;
fun context thy text = Proof_Context.init_global (theory thy text);
fun both ctxt = List.app (prints ctxt) [("x \<otimes> y", "f x y"), ("i \<otimes> j", "g i j")];
\<close>


section \<open>A symbol of HOL that a constant shares\<close>

ML \<open>
(*2.8: an ASCII form that is shared prints in the ASCII mode alone*)
val ctxt = context thy0 "notation f (infixr \<open>|\<close> 30)";
val _ = prints ctxt ("A \<or> B", "disj A B");
val _ = prints ctxt ("m | n", "f m n");
val _ = prints_in [Print_Mode.ASCII] ctxt ("A | B", "disj A B");
val _ = check "| reads by type"
  (reads ctxt ("(P::bool) | Q", "disj P Q") andalso reads ctxt ("(m::nat) | n", "f m n"));

(*2.8: the same for the ASCII form of a notation whose section is declared apart*)
val ctxt = context thy0 "notation mem (infix \<open>:\<close> 50)";
val _ = prints ctxt ("x \<in> A", "Set.member x (A::'a set)");
val _ = prints ctxt ("n : i", "mem n i");
val _ = prints_in [Print_Mode.ASCII] ctxt ("x : A", "Set.member x (A::'a set)");

(*2.8: both forms are shared: each mode has its own symbol*)
val ctxt = context thy0
  "notation f (infixr \<open>\<and>\<close> 35) notation (ASCII) f (infixr \<open>&\<close> 35)";
val _ = [("A \<and> B", "conj A B"), ("m \<and> n", "f m n")] |> List.app (prints ctxt);
val _ = [("A & B", "conj A B"), ("m & n", "f m n")]
  |> List.app (prints_in [Print_Mode.ASCII] ctxt);

(*2.8: a print-only notation of another print mode*)
val ctxt = context thy0 "notation pow (infixr \<open>^\<close> 80)";
val _ = [("x ^ n", "power (x::nat) n"), ("n ^ i", "pow n i")] |> List.app (prints ctxt);
val t = Syntax.read_term ctxt "power (x::nat) n";
val printed = print_in [Print_Mode.latex] ctxt t;
val _ = check ("a superscript in the LaTeX mode, got " ^ quote printed)
  (String.isSubstring "\<^bsup>n\<^esup>" printed andalso
   printed = print_in [Print_Mode.latex] \<^context> t);
\<close>


section \<open>What the translations around it see\<close>

ML \<open>
val no_such = Syntax.read_term \<^context> "\<nexists>m::nat. P m";

(*HOL's print rules, which are applied to the print AST, see an original constant, whether
  Isabelle prints it or it prints through its symbol: here Not*)
val ctxt_tilde = context thy0 "notation neg (\<open>~ _\<close> [40] 40)";
val ctxt = context thy0 "notation neg (\<open>\<not> _\<close> [40] 40)";
val _ = [ctxt_tilde, ctxt] |> List.app (fn ctxt =>
  (prints ctxt ("\<not> A", "Not A");
   prints ctxt ("\<not> A \<or> B", "Not A \<or> B");
   prints ctxt ("\<nexists>m. P m", "\<nexists>m::nat. P m")));
val _ = prints ctxt ("\<not> n", "neg n");
(*one that a print rule gives prints through its symbol too*)
val _ = prints ctxt ("\<not> surj u", "range (u :: nat \<Rightarrow> nat) \<noteq> UNIV");

(*Cons, whose print rules write the enumerations of lists*)
val ctxt_hash = context thy0 "notation f (infixr \<open>#\<close> 65)";
val _ = check "# is displaced"
  (constants (Proof_Context.theory_of ctxt_hash) "_infix_hash" =
    SOME (sort_strings [\<^const_name>\<open>Cons\<close>, \<^const_name>\<open>f\<close>], []));
val _ =
  [("[a, b]", "[a::nat, b]"), ("[a]", "[a::nat]"), ("a # ns", "Cons (a::nat) ns"),
   ("a # b # ns", "Cons (a::nat) (Cons b ns)"), ("m # n", "f m n")]
  |> List.app (prints ctxt_hash);
(*2.8: and the print AST translation of strings, which follows those rules*)
val _ = prints ctxt_hash ("''ab''", "''ab''");

(*2.8: a print rule written after the displacement names the constant by CONST*)
val ctxt_my = context thy0
  "notation f (infixl \<open>\<otimes>\<close> 70) notation g (infixl \<open>\<otimes>\<close> 70) \
  \syntax \"_my\" :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" (\<open>MY _ _\<close> [100, 100] 99) \
  \translations \"_my x y\" \<rightleftharpoons> \"CONST f x y\"";
val _ = [("MY a b", "f a b"), ("i \<otimes> j", "g i j")] |> List.app (prints ctxt_my);

(*design D 8.4: without folding by its name, though its format is in the print tables; the print
  rules see the constant*)
val ctxt' = Config.put Concept_Notation.folding false ctxt;
val _ = check "without folding, by its name"
  (print ctxt' (Syntax.read_term ctxt "Not A") = "Not A");
val _ = check "without folding, a print rule of HOL" (print ctxt' no_such = "\<nexists>m. P m");
\<close>


section \<open>A constant with two notations\<close>

ML \<open>
val two = "notation f (infixl \<open>##\<close> 70) notation f (infixl \<open>\<otimes>\<close> 70) ";
val thy1 = theory thy0 two;
val _ = prints (Proof_Context.init_global thy1) ("x \<otimes> y", "f x y");

(*2.8: the newest stays the newest when another constant displaces its symbol, by a declaration*)
val thy2 = theory thy1 "notation g (infixl \<open>\<otimes>\<close> 70)";
val ctxt2 = Proof_Context.init_global thy2;
val _ = check "\<otimes> is displaced"
  (constants thy2 "_infix_otimes" = SOME ([\<^const_name>\<open>f\<close>, \<^const_name>\<open>g\<close>], []));
val _ = both ctxt2;
val _ = prints ctxt2 ("foldr (\<otimes>) ns m", "foldr f ns m");
(*and by an import, in both orders*)
val left = finished "Left" [base] two;
val right = finished "Right" [base] "notation g (infixl \<open>\<otimes>\<close> 70)";
val _ = [[left, right], [right, left]]
  |> List.app (fn imports => both (Proof_Context.init_global (#1 (begin "Merged" imports))));

(*2.4: a removal takes the format from the print tables, as Isabelle does*)
val thy3 = theory thy2 "no_notation f (infixl \<open>\<otimes>\<close> 70)";
val _ = prints (Proof_Context.init_global thy3) ("x ## y", "f x y");
val _ = prints (Proof_Context.init_global thy3) ("i \<otimes> j", "g i j");
val _ = prints (context thy3 "no_notation f (infixl \<open>##\<close> 70)") ("f x y", "f x y");

(*2.8: a newer notation that is on no displaced symbol prints by Isabelle; the symbol still reads*)
val ctxt = context thy2 "notation f (infixl \<open>##\<close> 70)";
val _ = prints ctxt ("x ## y", "f x y");
val _ = prints ctxt ("i \<otimes> j", "g i j");
val _ = check "\<otimes> reads f" (reads ctxt ("(x::nat) \<otimes> y", "f x y"));
val ctxt = context thy2 "notation (output) f (\<open>F[_, _]\<close>)";
val printed = print ctxt (Syntax.read_term ctxt "f x y");
val _ = check ("a print-only notation, got " ^ quote printed) (printed = "F[x, y]");

(*2.8: a constant on two displaced symbols is as any other: it stays itself, and prints through
  the symbol of its newest notation*)
val ctxt = context thy2 "notation h (infixl \<open>##\<close> 70)";
val _ = both ctxt;
val _ = prints ctxt ("P ## Q", "h P Q");
val t = Syntax.read_term ctxt "f x y";
val _ = check "it stays its constant" (eq_list (op aconv) (Syntax.uncheck_terms ctxt [t], [t]));

(*2.8: with more operands than its notation has: the notation is at the head of the application*)
val ctxt = context thy0
  "consts h3 :: \"nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat\" \
  \notation g (infixl \<open>\<otimes>\<close> 70) notation h3 (infixl \<open>\<otimes>\<close> 70)";
val _ =
  [("a \<otimes> b", "h3 a b"), ("(a \<otimes> b) c", "h3 a b c"), ("(a \<otimes> b) c ^ n", "(h3 a b c) ^ n"),
   ("i \<otimes> j", "g i j")]
  |> List.app (prints ctxt);
(*by its name, with all of them, where the symbol does not read back*)
val ctxt = context thy0
  "consts c2 :: \"(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat\" \
  \notation gen (infixl \<open>\<otimes>\<close> 70) notation c2 (infixl \<open>\<otimes>\<close> 70)";
val _ = [("(u \<otimes> v) x", "c2 u v x"), ("gen u v x", "gen (u::nat \<Rightarrow> nat) v x")]
  |> List.app (prints ctxt);

(*2.8, design D 8.4: where the symbol does not read back, by its name, not in an older notation*)
val ctxt = context thy0
  "notation gen (infixl \<open>##\<close> 70) notation gen (infixl \<open>\<otimes>\<close> 70) notation f (infixl \<open>\<otimes>\<close> 70)";
val _ = [("P \<otimes> Q", "gen (P::bool) Q"), ("m \<otimes> n", "f m n"), ("gen m n", "gen (m::nat) n")]
  |> List.app (prints ctxt);

(*2.8: a constant prints in the notation that Isabelle would use for it; where Isabelle has none
  for it in the current print modes, as Isabelle prints it then, by its name*)
val ctxt = context thy0
  "notation f (infixl \<open>\<otimes>\<close> 70) notation (input) g (infixl \<open>\<otimes>\<close> 70)";
val _ = prints ctxt ("x \<otimes> y", "f x y");
val _ = prints ctxt ("g i j", "g i j");
val _ = check "\<otimes> reads g" (reads ctxt ("(i::int) \<otimes> j", "g i j"));
\<close>


section \<open>Local notation (2.6)\<close>

ML \<open>
(*2.8: a newer notation of times prints, at theory level, in a locale body and by write*)
val thy4 = theory thy0 "notation h (infixl \<open>*\<close> 70)";
val cdot = "notation times (infixl \<open>\<cdot>\<close> 70)";
val example = ("m \<cdot> n", "times (m::nat) n");
val _ = prints (Proof_Context.init_global thy4) ("m * n", "times (m::nat) n");
val _ = prints (Proof_Context.init_global thy4) ("P * Q", "h P Q");
val _ = prints (context thy4 cdot) example;
val (st, _) = run_state thy4 ("locale L begin " ^ cdot);
val _ = prints (Toplevel.context_of st) example;
val _ = prints (Toplevel.context_of (commands thy4 "end" st)) ("m * n", "times (m::nat) n");
val (st, _) = run_state thy4 "lemma True proof - write times (infixl \<open>\<cdot>\<close> 70)";
val _ = prints (Toplevel.context_of st) example;

(*4.2: a local declaration of a constant on the symbol makes no production, and its format is the
  newest there*)
val thy5 = theory thy2 "notation f (infixl \<open>##\<close> 70)";
val (st, _) = run_state thy5 "locale L begin notation f (infixl \<open>\<otimes>\<close> 50)";
val _ = check "no production"
  (length (productions_of (Proof_Context.syntax_of (Toplevel.context_of st)) \<^const_name>\<open>f\<close>) =
    length (productions_of (Sign.syntax_of thy5) \<^const_name>\<open>f\<close>));
val _ = both (Toplevel.context_of st);
val _ = prints (Toplevel.context_of (commands thy5 "end" st)) ("x ## y", "f x y");

(*2.6, 2.8: a local removal: f prints in the notation that is left, and g, which has none left,
  as Isabelle prints it then, by its name; the symbol still reads it*)
val (st, _) = run_state thy2 "context includes no otimes_syntax begin";
val _ = prints (Toplevel.context_of st) ("x ## y", "f x y");
val _ = prints (Toplevel.context_of st) ("g i j", "g i j");
val _ = check "a local removal: \<otimes> reads g"
  (reads (Toplevel.context_of st) ("(i::int) \<otimes> j", "g i j"));
val _ = both (Toplevel.context_of (commands thy2 "end" st));
\<close>


section \<open>A symbol that a concept asked for\<close>

ML \<open>
(*2.8: the output notation of = stays; HOL.eq prints through the symbol where it reads back*)
val thy6 = theory thy0
  "concept 'a eqs = eqv :: \"'a \<Rightarrow> 'a \<Rightarrow> bool\" (infixl \<open>=\<close> 50) + assumes eqs_triv: \"True\"";
val _ = check "= is displaced"
  (constants thy6 "_infix_eq" = SOME ([\<^const_name>\<open>HOL.eq\<close>], []));
val ctxt = Proof_Context.init_global thy6;
val _ = prints ctxt ("m = n", "HOL.eq (m::nat) n");
val _ = prints ctxt ("rel_fun (=) R a b", "rel_fun HOL.eq (R::nat \<Rightarrow> nat \<Rightarrow> bool) (a::nat \<Rightarrow> nat) b");
val _ = check "the section alone"
  (print ctxt (Const (\<^const_name>\<open>HOL.eq\<close>, \<^typ>\<open>nat \<Rightarrow> nat \<Rightarrow> bool\<close>)) = "(=)");
val ctxt = Toplevel.context_of (#1 (run_state thy6 "context eqs begin"));
val _ = prints ctxt ("x = y", "eqs.eqv \<S> (x::'a) y");
val _ = prints ctxt ("x =\<^sub>\<emptyset> y", "HOL.eq (x::'a) y");
val _ = prints ctxt ("m = n", "HOL.eq (m::nat) n");
\<close>

concept 'a ad = add :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>+\<close> 65) + assumes ad_triv: "True"
concept 'a mo = mop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes mo_triv: "True"

concept_instance zi: mo
  where mop = "(+) :: int \<Rightarrow> int \<Rightarrow> int" (transparent)
  done

context zi begin
notation plus (infixl \<open>+\<close> 65)
end

notation plus (infixl \<open>\<boxplus>\<close> 65)

text \<open>Isabelle's notation of \<open>plus\<close> is now \<open>\<boxplus>\<close>, which is on no displaced symbol: it comes after
  the forms without a structure that the sources give, and before every form with an index (2.8,
  design D 8.4).\<close>

ML \<open>
val _ = [("m \<boxplus> n", "plus (m::nat) n"), ("i \<boxplus> j", "plus (i::int) j")]
  |> List.app (prints \<^context>);
\<close>

context fixes R :: "int ad" (structure)
begin
ML \<open>
val _ = [("i \<boxplus> j", "plus (i::int) j"), ("i + j", "ad.add R (i::int) j")]
  |> List.app (prints \<^context>);
\<close>
end

context zi begin
ML \<open>val _ = prints \<^context> ("i + j", "plus (i::int) j");\<close>
end

end
