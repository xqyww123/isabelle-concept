theory Overloaded_Option_Test
  imports Concept.Concept
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md, 2.7): the
  option \<open>overloaded_syntax\<close> (test 9).  Commands run on values of theories
  (\<open>Overloaded_Syntax_Test\<close>).  Every failed check fails the build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

consts
  f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  g :: "int \<Rightarrow> int \<Rightarrow> int"
  h :: "bool \<Rightarrow> bool \<Rightarrow> bool"

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Overloaded_Option_Test";
val thy0 = \<^theory>;
val [f, g, h] = [\<^const_name>\<open>f\<close>, \<^const_name>\<open>g\<close>, \<^const_name>\<open>h\<close>];
val otimes = "_infix_otimes";
val option_off = "declare [[overloaded_syntax = false]] ";
val option_on = "declare [[overloaded_syntax = true]] ";
val notation_f = "notation f (infix \<open>\<otimes>\<close> 70) ";
val notation_g = "notation g (infix \<open>\<otimes>\<close> 70) ";
val notation_h = "notation h (infix \<open>\<otimes>\<close> 70) ";
(*a declaration on another symbol*)
val another = "consts other :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" notation other (infix \<open>\<boxtimes>\<close> 70) ";

(*\<otimes> is displaced with exactly these constants, each read by one parse tree, and the theory has
  nothing left to do*)
fun displaced thy cs =
  let val ctxt = Proof_Context.init_global thy in
    constants thy otimes = SOME (cs, []) andalso
    null (maps (productions_of (Sign.syntax_of thy)) cs) andalso
    own_infixes (Sign.syntax_of thy) otimes = 1 andalso
    forall (fn (c, example) => not (member (op =) cs c) orelse reads ctxt example)
     [(f, ("(m::nat) \<otimes> n", "f m n")), (g, ("(i::int) \<otimes> j", "g i j")),
      (h, ("(P::bool) \<otimes> Q", "h P Q"))] andalso
    Concept_Notation.complete thy
  end;

(*the option is off: Isabelle has the notation of these constants, the symbol is not displaced*)
fun left_to_isabelle thy cs =
  is_none (Concept_Notation.registration thy otimes) andalso
  not (Concept_Notation.complete thy) andalso
  forall (not o null o productions_of (Sign.syntax_of thy)) cs;
\<close>


section \<open>At theory level, in one theory and in the next\<close>

ML \<open>
val _ = check "it is on by default" (Config.get_global thy0 Concept_Notation.overloaded_syntax);

(*off: nothing is displaced, several parse trees as in Isabelle*)
val off = theory thy0 (option_off ^ notation_f ^ notation_g);
val _ = check "off" (left_to_isabelle off [f, g]);
val _ = check "off, in a child" (left_to_isabelle (child "C" off) [f, g]);

(*on again in the next theory: the theory is put in order before the declaration*)
val T1 = theory thy0 (option_off ^ notation_f);
val T2 = child "T2" T1;
val _ = check "off in T1" (left_to_isabelle T2 [f]);
val (thy2, ws2) = run T2 (option_on ^ notation_g);
val _ = check ("on in T2, got " ^ commas_quote ws2) (null ws2 andalso displaced thy2 [f, g]);

(*in one theory*)
val _ = check "off, f, on, g"
  (displaced (theory thy0 (option_off ^ notation_f ^ option_on ^ notation_g)) [f, g]);
val thy3 = theory off option_on;
val _ = check "on alone does nothing yet" (left_to_isabelle thy3 [f, g]);
val _ = check "the next theory begins in order" (displaced (child "C" thy3) [f, g]);
val thy4 = theory thy3 another;
val _ = check "off, f, g, on, a declaration on another symbol" (displaced thy4 [f, g]);
val below = child "C" thy4;
val _ = check "and in a child, with no pass"
  (displaced below [f, g] andalso Concept_Notation.grammar_passes below = 0);

(*a constant declared on a displaced symbol while the option is off*)
val thy5 = theory thy0 (notation_f ^ notation_g ^ option_off ^ notation_h);
val _ = check "it stands beside the symbol"
  (constants thy5 otimes = SOME ([f, g], []) andalso
   not (null (productions_of (Sign.syntax_of thy5) h)) andalso
   ambiguous (Proof_Context.init_global thy5) "(P::bool) \<otimes> Q");
val thy6 = theory thy5 (option_on ^ another);
val _ = check "it has joined" (displaced thy6 [f, g, h]);
val below = child "C" thy6;
val _ = check "and in a child, with no pass"
  (displaced below [f, g, h] andalso Concept_Notation.grammar_passes below = 0);
(*the beginning of a theory lets it join also with the option off (design D 2.7)*)
val _ = check "it joins at the beginning of the next theory"
  (constants (child "C" thy5) otimes = SOME ([f, g, h], []));
\<close>


section \<open>In a local context\<close>

ML \<open>
(*the value of a block has no effect: a definition and a notation are treated alike*)
val (st, ws) = run_state thy0
  ("context notes [[overloaded_syntax = false]] begin " ^
    "definition d :: \"int \<Rightarrow> int \<Rightarrow> int\" (infix \<open>\<otimes>\<close> 70) where \"d i j = i\" " ^
    notation_f ^ "end");
val thy7 = Toplevel.theory_of st;
val d = Sign.intern_const thy7 "d";
val _ = check ("a local value has no effect, got " ^ commas_quote ws)
  (null ws andalso constants thy7 otimes = SOME (sort_strings [d, f], []) andalso
   null (maps (productions_of (Sign.syntax_of thy7)) [d, f]) andalso
   Concept_Notation.complete thy7);
\<close>


section \<open>Off, at a merge\<close>

ML \<open>
(*2.7: what was displaced stays so, whatever an import brings back*)
val concept = Context.get_theory {long = false} thy0 "Concept";
val main = Context.get_theory {long = false} thy0 "Main";
val P = finished "P" [concept]
  ("consts pl :: \"bool \<Rightarrow> bool \<Rightarrow> bool\" notation pl (infixl \<open>+\<close> 65) " ^ option_off);
val Y = finished "Y" [main] "consts y :: nat";
val _ = [[P, Y], [Y, P]] |> List.app (fn imports =>
  let
    val (thy', ws) = begin "Q" imports;
    val syn = Sign.syntax_of thy';
    val plus = \<^const_name>\<open>plus\<close>;
  in
    check "the option is off" (not (Config.get_global thy' Concept_Notation.overloaded_syntax));
    check ("no message, got " ^ commas_quote ws) (null (mixfix_warnings ws));
    check "the production of plus is removed again"
      (null (productions_of syn plus) andalso own_infixes syn "_infix_plus" = 1);
    check "a + b"
      (reads (Proof_Context.init_global thy') ("(a::nat) + b", "plus (a::nat) b"))
  end);
\<close>

end
