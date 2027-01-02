theory Overloaded_Concept_Test
  imports Concept.Concept
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md, 2.3, 2.5 and
  section 5, \<open>register_template\<close>): a concept asks for a symbol that constants share, in one theory
  and by a merge, and constants are given a symbol that a concept asked for (test 15).  Every
  failed check fails the build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

consts
  f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  g :: "int \<Rightarrow> int \<Rightarrow> int"
  h :: "bool \<Rightarrow> bool \<Rightarrow> bool"

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Overloaded_Concept_Test";
val base = Theory.end_theory \<^theory>;
val [f, g, h] = [\<^const_name>\<open>f\<close>, \<^const_name>\<open>g\<close>, \<^const_name>\<open>h\<close>];
val otimes = "_infix_otimes";
fun asked thy = Option.map #asked (Concept_Notation.registration thy otimes);

(*in the block of a concept with the field mult on \<otimes>: one parse tree, read by type*)
fun reads_in_block ctxt mult =
  reads ctxt ("(x::'a) \<otimes> y", mult ^ " \<S> (x::'a) y") andalso
  reads ctxt ("(m::nat) \<otimes> n", "f m n") andalso reads ctxt ("(i::int) \<otimes> j", "g i j");

(*without types it is ambiguous (design D, item 9): f and g are candidates after the block's, in
  the order of the registration, which at a merge depends on that of the imports*)
fun candidates_in_block ctxt mult =
  let
    val msg = message (fn () => Syntax.read_term ctxt "x \<otimes> y");
    val lines = map_filter (try (unprefix "  ")) (split_lines (the_default "" msg));
  in
    first_line msg = SOME "Ambiguous notation \"\<otimes>\"" andalso
    (case map (hd o space_explode " ") lines of
      c :: cs => c = mult andalso eq_set (op =) (cs, ["f", "g"])
    | [] => false)
  end;
\<close>


section \<open>Displaced by sharing, then asked for by a concept\<close>

notation f (infixl \<open>\<otimes>\<close> 70)
notation g (infixl \<open>\<otimes>\<close> 70)

ML \<open>val _ = check "displaced by sharing" (asked \<^theory> = SOME false)\<close>

concept 'a osm = osm_mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<otimes>\<close> 70)
  + assumes osm_triv: "True"

ML \<open>
val thy = \<^theory>;
val _ = check "asked for by the concept" (asked thy = SOME true);
val _ = check "its constants and its production stay"
  (constants thy otimes = SOME ([f, g], []) andalso
   own_infixes (Sign.syntax_of thy) otimes = 1 andalso in_force thy otimes = "infixl \<open>\<otimes>\<close> 70");
\<close>

context osm
begin
ML \<open>
val _ = check "in the block" (reads_in_block \<^context> "osm.osm_mult");
val _ = check "the candidates in the block" (candidates_in_block \<^context> "osm.osm_mult");
\<close>
end


section \<open>By a merge (2.5)\<close>

ML \<open>
val left = finished "Left" [base]
  "concept 'a osl = osl_mult :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \<open>\<otimes>\<close> 70) + assumes osl_triv: \"True\"";
val right = finished "Right" [base] "notation f (infixl \<open>\<otimes>\<close> 70) notation g (infixl \<open>\<otimes>\<close> 70)";
val _ = check "asked for in one parent" (asked left = SOME true andalso asked right = SOME false);
val _ = [[left, right], [right, left]] |> List.app (fn imports =>
  let
    val (thy, ws) = begin "Merged" imports;
    val ctxt = Toplevel.context_of (#1 (run_state thy "context osl begin"));
  in
    check ("no message, got " ^ commas_quote ws) (null (mixfix_warnings ws));
    check "the disjunction of the requests" (asked thy = SOME true);
    check "the constants of both" (constants thy otimes = SOME ([f, g], []));
    check "one production" (own_infixes (Sign.syntax_of thy) otimes = 1);
    check "in the block" (reads_in_block ctxt "osl.osl_mult");
    check "the candidates in the block" (candidates_in_block ctxt "osl.osl_mult")
  end);
\<close>


section \<open>Constants on a symbol that a concept asked for\<close>

ML \<open>
val thy0 = #1 (begin "Below" [left]);
val here =
  Protocol_Message.clean_output
    (Position.here (#pos (the (Concept_Notation.registration thy0 otimes))));
fun warning own =
  "The mixfix syntax of \"\<otimes>\" is already specified as infixl \<open>\<otimes>\<close> 70" ^ here ^
    ", and the incompatible specification " ^ quote own ^ " in the notation of \"h\" is ignored" ^
    "\nPlease use the attribute \"notation_precedence\" to give \"\<otimes>\" another precedence";
fun joined thy =
  constants thy otimes = SOME ([h], []) andalso null (productions_of (Sign.syntax_of thy) h) andalso
  reads (Proof_Context.init_global thy) ("(P::bool) \<otimes> Q \<otimes> R", "h (h P Q) R");

(*2.3: read by the production in force, with the warning on the command*)
val (thy1, ws1) = run thy0 "notation h (infixr \<open>\<otimes>\<close> 65)";
val _ = check ("the warning, got " ^ commas_quote ws1) (ws1 = [warning "infixr \<open>\<otimes>\<close> 65"]);
val _ = check "one parse tree, here and in a child" (joined thy1 andalso joined (child "C" thy1));
(*the same for a constant that is on the symbol already*)
val (thy2, ws2) = run thy1 "notation h (infix \<open>\<otimes>\<close> 60)";
val _ = check ("the warning again, got " ^ commas_quote ws2) (ws2 = [warning "infix \<open>\<otimes>\<close> 60"]);
val _ = check "one parse tree still" (joined thy2 andalso joined (child "C" thy2));
\<close>

end
