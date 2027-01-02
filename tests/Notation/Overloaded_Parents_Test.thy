theory Overloaded_Parents_Test
  imports Overloaded_Lib_A Overloaded_Stock_Lib Overloaded_Stock_Lib2
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md): parents
  without overloaded syntax, and how many passes over the grammar the beginning of a theory makes
  (tests 5 and 7).  Such a parent is a theory that imports sessions of HOL alone: it has no entry in
  the theory data of session \<open>Concept\<close>, so \<open>Concept_Notation.complete\<close> gives the empty value
  \<open>false\<close> there, and the merge of theory data never sees it.  The theories are begun in ML
  (\<open>Overloaded_Syntax_Test\<close>).  Every failed check fails the build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Overloaded_Parents_Test";
val thy = \<^theory>;
val lib = Context.get_theory {long = false} thy;
val main = lib "Main";
val concept = lib "Concept";
val lib_A = lib "Overloaded_Lib_A";
val stock = lib "Overloaded_Stock_Lib";
val stock2 = lib "Overloaded_Stock_Lib2";
val times = \<^const_abbrev>\<open>Product_Type.Times\<close>;
val otimes = "_infix_otimes";
val oplus = "_infix_oplus";
val [sf, sg, sh] =
  [\<^const_name>\<open>sf\<close>, \<^const_name>\<open>sg\<close>, \<^const_name>\<open>sh\<close>];
val [sp, sq] = [\<^const_name>\<open>sp\<close>, \<^const_name>\<open>sq\<close>];
\<close>


section \<open>Parents that never had overloaded syntax (2.5; test 5)\<close>

ML \<open>
(*5: no entry reads as not complete*)
val _ = check "a parent without overloaded syntax is not complete"
  (not (Concept_Notation.complete stock) andalso
   null (Concept_Notation.recorded stock otimes) andalso not (Concept_Notation.complete main));
val _ = check "a theory with it is complete"
  (Concept_Notation.complete concept andalso Concept_Notation.complete lib_A andalso
   Concept_Notation.complete thy);

(*2.5 (b): this theory is such a merge: \<otimes> is shared in one such parent, \<oplus> by two*)
val syn = Sign.syntax_of thy;
val _ = check "\<otimes>, shared within one parent"
  (constants thy otimes = SOME (sort_strings [sf, sg, sh], []) andalso
   in_force thy otimes = "infixl \<open>\<otimes>\<close> 60" andalso targets thy otimes = [sg, sf, sh]);
val _ = check "\<oplus>, shared by two parents"
  (constants thy oplus = SOME (sort_strings [sp, sq], []) andalso
   targets thy oplus = [sq, sp]);
val _ = check "no production of theirs"
  (forall (null o productions_of syn) [sf, sg, sh, sp, sq] andalso
   own_infixes syn otimes = 1 andalso own_infixes syn oplus = 1);
val ctxt = \<^context>;
val _ = check "read by type"
  (reads ctxt ("(i::int) \<oplus> j", "sp i j") andalso reads ctxt ("(m::nat) \<oplus> n", "sq m n") andalso
   reads ctxt ("(m::nat) \<otimes> n", "sf m n") andalso reads ctxt ("(P::bool) \<otimes> Q", "sh P Q"));

(*2.3: a later declaration joins*)
val (thy1, ws1) =
  run thy "consts sr :: \"bool \<Rightarrow> bool \<Rightarrow> bool\" notation sr (infixl \<open>\<oplus>\<close> 65)";
val _ = check ("a later notation joins, got " ^ commas_quote ws1)
  (null ws1 andalso reads (Proof_Context.init_global thy1) ("(P::bool) \<oplus> Q", "sr P Q") andalso
   null (productions_of (Sign.syntax_of thy1) (Sign.intern_const thy1 "sr")));

(*a parent without overloaded syntax brings the second constant, in both orders of the imports*)
val one = finished "One" [concept]
  "consts of1 :: \"bool \<Rightarrow> bool \<Rightarrow> bool\" notation of1 (infixl \<open>\<oplus>\<close> 65)";
val _ = check "one constant is not displaced" (is_none (Concept_Notation.registration one oplus));
val _ =
  [([one, stock], [sp, "One.of1"]), ([stock, one], ["One.of1", sp])]
  |> List.app (fn (imports, record) =>
    let
      val (thy', ws) = begin "Two" imports;
      val syn = Sign.syntax_of thy';
    in
      check "the record follows the imports" (targets thy' oplus = record);
      check "the second constant displaces"
        (constants thy' oplus = SOME (sort_strings [sp, "One.of1"], []) andalso
         null (productions_of syn sp) andalso null (productions_of syn "One.of1"));
      check "nothing is said of \<oplus>"
        (forall (not o String.isSubstring "\<oplus>") (mixfix_warnings ws))
    end);
\<close>

text \<open>A parent that has displaced \<open>\<times>\<close>, and one that imports \<open>Main\<close> and brings the production of
  \<open>Times\<close> back.\<close>

ML \<open>
val P = finished "P" [concept]
  "consts pr :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" notation pr (infixr \<open>\<times>\<close> 80)";
val Y = finished "Y" [main] "consts y :: nat";
val _ = check "Y has the production of Times"
  (not (null (productions_of (Sign.syntax_of Y) times)));
val _ = [[P, Y], [Y, P]] |> List.app (fn imports =>
  let
    val (thy', ws) = begin "Q" imports;
    val syn = Sign.syntax_of thy';
    val ctxt = Proof_Context.init_global thy';
  in
    check ("no message, got " ^ commas_quote ws) (null (mixfix_warnings ws));
    check "the production of Times is removed again"
      (null (productions_of syn times) andalso own_infixes syn "_infix_times" = 1);
    check "its constants"
      (constants thy' "_infix_times" = SOME (sort_strings ["P.pr", times], []));
    check "\<times> is read by type"
      (reads ctxt
        ("(A::'a set) \<times> (B::'b set)", "Product_Type.Times (A::'a set) (B::'b set)") andalso
       reads ctxt ("(m::nat) \<times> n", "pr m n"))
  end);
\<close>


section \<open>Passes over the grammar (2.5, 5; test 7)\<close>

ML \<open>
val passes = Concept_Notation.grammar_passes;
fun state thy' = (passes thy', Concept_Notation.complete thy');
fun below imports = state (#1 (begin "D" imports));

(*one complete parent: none, with the option on and off*)
val _ = check "one complete parent" (below [lib_A] = (0, true));
val _ = check "one complete parent with displaced symbols" (below [P] = (0, true));
val off = finished "Off" [P] "declare [[overloaded_syntax = false]]";
val _ = check "one complete parent, the option off" (below [off] = (0, true));

(*two complete parents: none where no symbol is shared anew, else one and no reading of the
  whole grammar for the record*)
val other = finished "Other" [concept]
  "consts ot :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" notation ot (infixl \<open>\<boxtimes>\<close> 70)";
val _ = check "two complete parents with nothing in common"
  (below [lib_A, other] = (0, true));
val second = finished "Second" [concept]
  "consts se :: \"int \<Rightarrow> int \<Rightarrow> int\" notation se (infixl \<open>\<boxtimes>\<close> 70)";
val _ = check "two complete parents that share a symbol"
  (below [other, second] = (1, true));
(*a parent that is not complete: one for the record, and one more where a symbol is displaced*)
val _ = check "a parent that is not complete"
  (below [lib_A, Y] = (1, true) andalso below [P, Y] = (2, true));

(*a declaration: none for a symbol with one constant, one where it displaces; they are not
  inherited*)
val thy2 = #1 (begin "E" [other]);
val thy3 = theory thy2 "consts e1 :: \"int \<Rightarrow> int \<Rightarrow> int\" notation e1 (infixl \<open>\<boxplus>\<close> 65)";
val _ = check "a first constant" (state thy3 = (0, true));
val thy4 = theory thy3 "notation e1 (infixl \<open>\<boxtimes>\<close> 70)";
val _ = check "a second constant" (state thy4 = (1, true));
val _ = check "in a child" (state (child "F" thy4) = (0, true));

(*a package's registration and the attribute: one to find the productions of the symbol, one to
  displace them; none for a symbol that a package has asked for already*)
fun register thy' =
  thy' |> Concept_Notation.register_template (Proof_Context.init_global thy')
    {name = "c", typ = \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>,
     mixfix = Infixl (Input.string "\<boxplus>", 65, Position.no_range)} |> #2;
val registered = register thy3;
val _ = check ("a registration, got " ^ string_of_int (passes registered))
  (passes registered = 2 andalso passes (register registered) = 2);
val thy5 = theory thy3 "declare [[notation_precedence infixl \<open>\<boxplus>\<close> 70]]";
val _ = check ("the attribute, got " ^ string_of_int (passes thy5)) (passes thy5 = 2);
\<close>

end
