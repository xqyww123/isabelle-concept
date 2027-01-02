theory Overloaded_Not_Shared_Test
  imports Concept.Concept
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md, 2.1, 2.3):
  symbols that sharing does not displace (tests 10 and 16): those with one constant, and those
  with a production of a constant of Pure, of a syntax constant, or on propositions of Pure.
  Commands run on values of theories (\<open>Overloaded_Syntax_Test\<close>).  Every failed check fails the
  build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

consts
  e1 :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  e2 :: "int \<Rightarrow> int \<Rightarrow> int"
  b1 :: "(nat \<Rightarrow> nat) \<Rightarrow> nat"
  b2 :: "(int \<Rightarrow> int) \<Rightarrow> int"
  pr :: "bool \<Rightarrow> bool \<Rightarrow> prop"

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Overloaded_Not_Shared_Test";
val thy0 = \<^theory>;
val base = Theory.end_theory thy0;
val [e1, e2, b1, b2] =
  [\<^const_name>\<open>e1\<close>, \<^const_name>\<open>e2\<close>, \<^const_name>\<open>b1\<close>, \<^const_name>\<open>b2\<close>];
fun stock thy c = not (null (productions_of (Sign.syntax_of thy) c));
\<close>


section \<open>One constant (2.1, 2.2; test 16)\<close>

ML \<open>
val otimes = "_infix_otimes";
val thy1 = theory thy0 "notation e1 (infixl \<open>\<otimes>\<close> 70)";
val _ = [thy1, child "C" thy1] |> List.app (fn thy =>
  let
    val ctxt = Proof_Context.init_global thy;
    val t = Syntax.read_term ctxt "m \<otimes> n";
  in
    check "a symbol with one constant keeps its production"
      (is_none (Concept_Notation.registration thy otimes) andalso stock thy e1 andalso
       own_infixes (Sign.syntax_of thy) otimes = 0 andalso targets thy otimes = [e1]);
    check "it is read and printed as in Main"
      (reads ctxt ("m \<otimes> n", "e1 m n") andalso print ctxt t = "m \<otimes> n" andalso
       reads ctxt ("(A::'a set) \<times> (B::'b set)", "Product_Type.Times (A::'a set) (B::'b set)"))
  end);
\<close>


section \<open>A constant of Pure (2.3; test 10)\<close>

ML \<open>
val notation_e1 = "notation e1 (infixl \<open>\<equiv>\<close> 50) ";
val notation_e2 = "notation e2 (infixl \<open>\<equiv>\<close> 50) ";
val left = finished "Left" [base] notation_e1;
val right = finished "Right" [base] notation_e2;
val _ =
  [("at theory level", theory thy0 (notation_e1 ^ notation_e2)),
   ("by a merge", #1 (begin "Merged" [left, right]))]
  |> List.app (fn (name, thy) =>
    (check ("\<equiv> is not displaced, " ^ name)
      (is_none (Concept_Notation.registration thy "_infix_equiv") andalso
       stock thy e1 andalso stock thy e2 andalso stock thy \<^const_name>\<open>Pure.eq\<close>);
     check ("f x \<equiv> g x, " ^ name)
      (case #1 (Thread_Messages.warnings (fn () =>
          Syntax.read_prop (Proof_Context.init_global thy) "f x \<equiv> g x")) of
        Const (\<^const_name>\<open>Pure.eq\<close>, _) $ (Free ("f", _) $ _) $ (Free ("g", _) $ _) => true
      | _ => false)));
\<close>


section \<open>A constant on propositions of Pure (2.3)\<close>

ML \<open>
(*=simp=> of HOL takes and gives propositions, which a production of terms cannot read*)
val simp_implies = \<^const_name>\<open>simp_implies\<close>;
val implies = Concept_Notation.key_name
  [Concept_Notation.Term_Slot, Concept_Notation.Delimiter "=simp=>", Concept_Notation.Term_Slot];
val thy6 = theory thy0 "notation e1 (infixr \<open>=simp=>\<close> 1)";
val _ = check "nothing is displaced"
  (is_none (Concept_Notation.registration thy6 implies) andalso
   stock thy6 e1 andalso stock thy6 simp_implies andalso
   targets thy6 implies = [e1, simp_implies]);
fun read_implies thy =
  Thread_Messages.warnings (fn () =>
    Syntax.read_prop (Proof_Context.init_global thy) "PROP P =simp=> PROP Q");
val _ = check "PROP P =simp=> PROP Q reads as before"
  (case (read_implies thy6, read_implies thy0) of
    ((t, []), (u, [])) => t aconv u andalso head_of t aconv \<^Const>\<open>simp_implies\<close>
  | _ => false);

(*one that only gives a proposition, and that arrives at a displaced symbol: it stands beside*)
val thy7 = theory thy0
  "notation e1 (infixl \<open>\<otimes>\<close> 70) notation e2 (infixl \<open>\<otimes>\<close> 70) notation pr (infixl \<open>\<otimes>\<close> 70)";
val _ = check "a constant that gives a proposition does not join"
  (constants thy7 "_infix_otimes" = SOME ([e1, e2], []) andalso
   stock thy7 \<^const_name>\<open>pr\<close> andalso not (stock thy7 e1) andalso not (stock thy7 e2));
\<close>


section \<open>A syntax constant (2.3; test 10)\<close>

ML \<open>
val syntax_line = "syntax \"_mine\" :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \<open>\<otimes>\<close> 70) ";
val no_syntax_line = "no_syntax \"_mine\" :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \<open>\<otimes>\<close> 70) ";
val two = "notation e1 (infixl \<open>\<otimes>\<close> 70) notation e2 (infixl \<open>\<otimes>\<close> 70) ";
val thy2 = theory thy0 (syntax_line ^ two);
val _ = check "a syntax line before two notations"
  (is_none (Concept_Notation.registration thy2 otimes) andalso
   stock thy2 e1 andalso stock thy2 e2 andalso
   targets thy2 otimes = [e2, e1, "_mine"]);
val (thy3, ws3) = run thy2 no_syntax_line;
val _ = check ("the symbol is displaced when it is gone, got " ^ commas_quote ws3)
  (null ws3 andalso constants thy3 otimes = SOME ([e1, e2], []) andalso
   not (stock thy3 e1) andalso not (stock thy3 e2) andalso
   own_infixes (Sign.syntax_of thy3) otimes = 1 andalso
   reads (Proof_Context.init_global thy3) ("(m::nat) \<otimes> n", "e1 m n"));

(*the other order: the symbol stays displaced, and the production stands beside it*)
val thy4 = theory thy0 (two ^ syntax_line);
val _ = check "a syntax line after two notations"
  (constants thy4 otimes = SOME ([e1, e2], []) andalso
   own_infixes (Sign.syntax_of thy4) otimes = 1 andalso
   targets thy4 otimes = ["_mine", e2, e1] andalso
   length (Syntax.get_xprods
     (fn Syntax_Ext.XProd (_, _, c, _) => c = "_mine") (Sign.syntax_of thy4)) = 2);
\<close>


section \<open>A binder (2.3; test 10)\<close>

ML \<open>
val thy5 = theory thy0
  "notation b1 (binder \<open>\<Otimes>\<close> 10) notation b2 (binder \<open>\<Otimes>\<close> 10)";
val _ = check "two constants with one binder"
  (is_none (Concept_Notation.registration thy5 "_binder_Otimes") andalso
   length (Concept_Notation.recorded thy5 "_binder_Otimes") = 2 andalso
   (case #1 (Thread_Messages.warnings (fn () =>
       Syntax.read_term (Proof_Context.init_global thy5) "\<Otimes>x. (f x :: nat)")) of
     Const (c, _) $ _ => c = b1 | _ => false));
\<close>

end
