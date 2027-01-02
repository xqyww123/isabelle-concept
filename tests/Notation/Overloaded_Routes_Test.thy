theory Overloaded_Routes_Test
  imports Stock_Concept_Lib Stock_Lib
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md): the routes by
  which a notation enters a theory, each of which acts at once, at theory level and in a block
  whose target is the theory (tests 1 to 3).  Commands run on values of this theory
  (\<open>Overloaded_Syntax_Test.run\<close>).  Every failed check fails the build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Overloaded_Routes_Test";
val times = \<^const_abbrev>\<open>Product_Type.Times\<close>;
\<close>

concept 'a og = og_el :: "'a set"

consts
  gprod :: "'a og \<Rightarrow> 'b og \<Rightarrow> ('a \<times> 'b) og"
  nprod :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  iprod :: "int \<Rightarrow> int \<Rightarrow> int"
  bprod :: "bool \<Rightarrow> bool \<Rightarrow> bool"


section \<open>A notation at theory level (test 1)\<close>

ML \<open>
val thy = \<^theory>;
(*2.2: a symbol with one constant is not displaced*)
val _ = check "\<times> has one constant" (is_none (Concept_Notation.registration thy "_infix_times"));

(*2.1, 2.4: the second constant displaces the symbol at once*)
val (thy1, ws1) =
  run thy "notation gprod (infixr \<open>\<times>\<close> 80) notation nprod (infixr \<open>\<times>\<close> 80)";
val _ = check "no message" (null ws1);
val _ = check "the constants of \<times>"
  (constants thy1 "_infix_times" =
    SOME (sort_strings [times, \<^const_name>\<open>gprod\<close>, \<^const_name>\<open>nprod\<close>], []));
(*5: the record has the productions that left the grammar, latest first*)
val _ = check "the record of \<times>"
  (targets thy1 "_infix_times" = [\<^const_name>\<open>nprod\<close>, \<^const_name>\<open>gprod\<close>, times]);
val syn1 = Sign.syntax_of thy1;
val _ = check "no production targets a constant of \<times>"
  (forall (null o productions_of syn1) [times, \<^const_name>\<open>gprod\<close>, \<^const_name>\<open>nprod\<close>]);
val _ = check "one production of the symbol's own" (own_infixes syn1 "_infix_times" = 1);

val ctxt1 = Proof_Context.init_global thy1;
fun reads_products ctxt =
  reads ctxt ("(G::'a og) \<times> (K::'b og)", "gprod (G::'a og) (K::'b og)") andalso
  reads ctxt ("(G::'a og) \<times> (K::'b og) \<times> (L::'c og)",
    "gprod (G::'a og) (gprod (K::'b og) (L::'c og))") andalso
  reads ctxt ("(A::'a set) \<times> (B::'b set)", "Product_Type.Times (A::'a set) (B::'b set)") andalso
  reads ctxt ("(A::'a set) \<times> (B::'b set) \<times> (C::'c set)",
    "Product_Type.Times (A::'a set) (Product_Type.Times (B::'b set) (C::'c set))");
val _ = check "G \<times> K, G \<times> K \<times> L and the set products" (reads_products ctxt1);
val _ = check "the constant on a plain type"
  (reads ctxt1 ("(m::nat) \<times> n", "nprod (m::nat) n"));
(*2.8: each prints as written*)
val _ =
  [("G \<times> K", "gprod (G::'a og) (K::'b og)"),
   ("G \<times> K \<times> L", "gprod (G::'a og) (gprod (K::'b og) (L::'c og))"),
   ("A \<times> B", "Product_Type.Times (A::'a set) (B::'b set)"),
   ("m \<times> n", "nprod m n")]
  |> List.app (prints ctxt1);

(*2.4: nothing is left for a theory that imports this one*)
val below = child "Below" thy1;
val _ = check "the same in a child" (reads_products (Proof_Context.init_global below));
val _ = check "no pass over the grammar there" (Concept_Notation.grammar_passes below = 0);
\<close>


section \<open>The other routes at theory level (test 2)\<close>

bundle bprod_syntax
begin
notation bprod (infixr \<open>\<times>\<close> 80)
end

locale bprod_loc
begin
notation bprod (infixr \<open>\<times>\<close> 80)
end

ML \<open>
val thy = \<^theory>;
val _ = check "the notation of a bundle and of a locale body is not the theory's"
  (is_none (Concept_Notation.registration thy "_infix_times"));

(*each route gives \<times> to a constant of type T: the text of the commands, the constant*)
fun routes consts =
 [("definition",
   "definition rdef :: \"bool \<Rightarrow> bool \<Rightarrow> bool\" (infixr \<open>\<times>\<close> 80) where \"rdef a b = a\"", "rdef"),
  ("abbreviation",
   "abbreviation rabb :: \"bool \<Rightarrow> bool \<Rightarrow> bool\" (infixr \<open>\<times>\<close> 80) \
   \where \"rabb a b \<equiv> a \<and> (b \<longrightarrow> a)\"", "rabb"),
  ("unbundle", "unbundle bprod_syntax", "bprod")] @
  (if consts then
    [("consts", "consts rcon :: \"bool \<Rightarrow> bool \<Rightarrow> bool\" (infixr \<open>\<times>\<close> 80)", "rcon"),
     ("interpretation", "interpretation l: bprod_loc .", "bprod")]
   else [("global_interpretation", "global_interpretation l: bprod_loc .", "bprod")]);

(*whether the grammar of ctxt has \<times> displaced with c, and reads it; c prints as written (2.8),
  for its format is in the print tables of a block too (2.4)*)
fun displaced_with ctxt c =
  let
    val c' = #1 (dest_Const (Proof_Context.read_const {proper = true, strict = false} ctxt c));
    val syn = Proof_Context.syntax_of ctxt;
  in
    (case constants (Proof_Context.theory_of ctxt) "_infix_times" of
      SOME (cs, _) => member (op =) cs c'
    | NONE => false) andalso
    null (productions_of syn c') andalso null (productions_of syn times) andalso
    own_infixes syn "_infix_times" = 1 andalso
    reads ctxt ("(a::bool) \<times> b", c ^ " (a::bool) b") andalso
    reads ctxt ("(A::'a set) \<times> (B::'b set)", "Product_Type.Times (A::'a set) (B::'b set)") andalso
    (prints ctxt ("a \<times> b", c ^ " (a::bool) b"); true)
  end;

(*2.4: every route acts at once*)
val _ = routes true |> List.app (fn (name, text, c) =>
  let val (thy', ws) = run thy text in
    check (name ^ ": no message, got " ^ commas_quote ws) (null ws);
    check name (displaced_with (Proof_Context.init_global thy') c)
  end);

(*2.4: several declarations of one command, in their order: the first is in force*)
val (thy2, ws2) =
  run thy "notation nprod (infixl \<open>\<otimes>\<otimes>\<close> 70) and iprod (infixr \<open>\<otimes>\<otimes>\<close> 65)";
val two = Concept_Notation.key_name
  [Concept_Notation.Term_Slot, Concept_Notation.Delimiter "\<otimes>\<otimes>", Concept_Notation.Term_Slot];
val _ = check "two declarations of one command"
  (constants thy2 two = SOME (sort_strings [\<^const_name>\<open>nprod\<close>, \<^const_name>\<open>iprod\<close>], []) andalso
   in_force thy2 two = "infixl \<open>\<otimes>\<otimes>\<close> 70" andalso
   forall (null o productions_of (Sign.syntax_of thy2)) [\<^const_name>\<open>nprod\<close>, \<^const_name>\<open>iprod\<close>]);
val _ = check ("the warning for the second, got " ^ commas_quote ws2)
  (ws2 =
    ["The mixfix syntax of \"\<otimes>\<otimes>\" is already specified as infixl \<open>\<otimes>\<otimes>\<close> 70 by \"nprod\", and the incompatible specification \"infixr \<open>\<otimes>\<otimes>\<close> 65\" in the notation of \"iprod\" is ignored" ^
      "\nPlease use the attribute \"notation_precedence\" to give \"\<otimes>\<otimes>\" another precedence"]);
\<close>

text \<open>The declarations that \<open>Stock_Merge_Test\<close> makes with the option off, on top of symbols that a
  concept asked for, with the option on: each acts at once (2.4).\<close>

ML \<open>
val thy = \<^theory>;
val here = Protocol_Message.clean_output
  (Position.here (#pos (the (Concept_Notation.registration thy "_infix_oplus"))));
val (thy3, ws3) = run thy
  "definition pmul :: \"int \<Rightarrow> int \<Rightarrow> int\" (infixl \<open>\<otimes>\<close> 70) where \"pmul i j = i * j\" \
  \definition padd :: \"int \<Rightarrow> int \<Rightarrow> int\" (infixr \<open>\<oplus>\<close> 65) where \"padd i j = i + j\" \
  \unbundle smul_syntax";
val const = Sign.intern_const thy3;
val _ = check "no production targets a constant declared on top of a registered symbol"
  (forall (null o productions_of (Sign.syntax_of thy3)) [const "pmul", const "padd", \<^const_name>\<open>smul\<close>]);
val _ = check ("the warning for padd alone, got " ^ commas_quote ws3)
  (ws3 =
    ["The mixfix syntax of \"\<oplus>\" is already specified as infixl \<open>\<oplus>\<close> 65" ^ here ^ ", and the incompatible specification \"infixr \<open>\<oplus>\<close> 65\" in the notation of \"padd\" is ignored" ^
      "\nPlease use the attribute \"notation_precedence\" to give \"\<oplus>\" another precedence"]);
val ctxt3 = Proof_Context.init_global thy3;
val _ = check "i \<otimes> j reads pmul" (reads ctxt3 ("(i::int) \<otimes> j", "pmul i j"));
val _ = check "m \<otimes> n reads smul" (reads ctxt3 ("(m::nat) \<otimes> n", "smul m n"));
val _ = check "i \<oplus> j \<oplus> k reads by the production in force"
  (reads ctxt3 ("(i::int) \<oplus> j \<oplus> k", "padd (padd i j) k"));
\<close>


section \<open>In blocks whose target is the theory (test 3)\<close>

class oc

consts ocon :: "nat \<Rightarrow> nat"

bundle other_syntax
begin
notation nprod (infixl \<open>\<oslash>\<close> 70)
end

ML \<open>
val thy = \<^theory>;

(*the blocks: how each opens, what it needs before it ends, how it ends*)
val blocks =
 [("context", "context begin", "", "end"),
  ("context includes", "context includes other_syntax begin", "", "end"),
  ("instantiation", "instantiation nat :: oc begin", "instance ..", "end"),
  ("overloading", "overloading ocon' \<equiv> \"ocon :: nat \<Rightarrow> nat\" begin",
    "definition ocon' :: \"nat \<Rightarrow> nat\" where \"ocon' n = n\"", "end"),
  ("nested context", "context begin context begin", "", "end end")];

(*2.4: the copy that a block keeps of a declaration adds nothing to the block's grammar*)
val _ =
  blocks |> List.app (fn (block, opening, needed, ending) =>
    (("notation", "notation bprod (infixr \<open>\<times>\<close> 80)", "bprod") :: routes false)
    |> List.app (fn (route, text, c) =>
        let
          val (st, ws) = run_state thy (opening ^ " " ^ text);
          val st' = commands thy (needed ^ " " ^ ending) st;
          val name = route ^ " in " ^ block;
        in
          check (name ^ ": no message, got " ^ commas_quote ws) (null ws);
          check (name ^ ", inside the block") (displaced_with (Toplevel.context_of st) c);
          check (name ^ ", after the block") (displaced_with (Toplevel.context_of st') c)
        end));

(*two constants of a new symbol in one block: the stored copy of the first leaves too*)
val (st, ws) = run_state thy
  "context begin notation nprod (infixl \<open>\<boxtimes>\<close> 70) notation iprod (infixl \<open>\<boxtimes>\<close> 70)";
val ctxt = Toplevel.context_of st;
val _ = check "two notations of a new symbol in one block"
  (null ws andalso
   forall (null o productions_of (Proof_Context.syntax_of ctxt))
     [\<^const_name>\<open>nprod\<close>, \<^const_name>\<open>iprod\<close>] andalso
   reads ctxt ("(m::nat) \<boxtimes> n", "nprod m n") andalso reads ctxt ("(i::int) \<boxtimes> j", "iprod i j"));
\<close>


section \<open>An indexed notation on a displaced symbol (2.3)\<close>

record 'a ms = ms_mul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

ML \<open>
val thy4 = theory \<^theory>
  "notation nprod (infixl \<open>\<boxtimes>\<close> 70) notation iprod (infixl \<open>\<boxtimes>\<close> 70)";
val ms_mul = \<^const_name>\<open>ms_mul\<close>;
val originals = sort_strings [\<^const_name>\<open>nprod\<close>, \<^const_name>\<open>iprod\<close>];
val indexed = "ms_mul (infixl \<open>\<boxtimes>\<index>\<close> 70)";
val example = ("x \<boxtimes>\<^bsub>(R::'a ms)\<^esub> y", "ms_mul (R::'a ms) x y");

(*it is recorded as an indexed constant of the symbol, and no production and no parse rule of it
  is in the grammar, here the one of the context too*)
fun taken st =
  let
    val ctxt = Toplevel.context_of st;
    val syn = Proof_Context.syntax_of ctxt;
  in
    constants (Toplevel.theory_of st) "_infix_boxtimes" = SOME (originals, [ms_mul]) andalso
    null (productions_of syn ms_mul) andalso
    null (Syntax.parse_rules syn (Lexicon.mark_indexed (Lexicon.mark_const ms_mul))) andalso
    reads ctxt example
  end;
val (st1, ws1) = run_state thy4 ("notation " ^ indexed);
val (st2, ws2) = run_state thy4 ("context begin notation " ^ indexed);
val _ =
  [("at theory level", st1), ("in a block", st2), ("after the block", commands thy4 "end" st2)]
  |> List.app (fn (name, st) => check ("an indexed notation " ^ name) (taken st));
val _ = check "no message on the mixfix syntax" (null (mixfix_warnings (ws1 @ ws2)));

(*2.4: and a removal takes it off*)
val thy5 = theory (Toplevel.theory_of st1) ("no_notation " ^ indexed);
val _ = check "no_notation of an indexed notation"
  (constants thy5 "_infix_boxtimes" = SOME (originals, []) andalso
   is_some (message (fn () =>
     Syntax.read_term (Proof_Context.init_global thy5) (#1 example))));
\<close>

end
