theory Emptyset_Test
  imports Concept.Concept
begin

text \<open>The \<open>\<emptyset>\<close> index \<open>k\<^sub>\<emptyset>\<close>: what the type has of its own (notation plan 6.1 "带下标的写法里的下标",
  6.4 first step (a), "名字的带下标写法", "打印" step 3; texts in 10.1).  Every failed check fails
  the build.\<close>

ML \<open>
fun check name b = if b then () else error ("Emptyset_Test: failed: " ^ name);
fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));
fun reads ctxt s e = Syntax.read_term ctxt s aconv Syntax.read_term ctxt e;
fun print ctxt t = Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term ctxt) t);
(*t prints as s, and s reads back as t*)
fun prints ctxt s t =
  let val printed = print ctxt t in
    check ("prints " ^ quote s ^ ", got " ^ quote printed) (printed = s);
    check ("reads back " ^ quote s) (Syntax.read_term (Variable.declare_term t ctxt) s aconv t)
  end;
fun has sub s = String.isSubstring sub s;
(*the lines of the list of notations (8.7), and its line of +\<^sub>\<emptyset>*)
fun notation_list ctxt names =
  map Protocol_Message.clean_output
    (Print_Mode.setmp [] (fn () => Concept_Notation.notation_lines ctxt {names = names}) ());
val plus_line = "infixl \<open>+\<^sub>\<emptyset>\<close> 65    ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  plus";

(*the messages, kept in a file to be read*)
val messages_file = \<^master_dir> + \<^path>\<open>emptyset_test.out\<close>;
val _ = File.write messages_file "";
fun keep label msg = File.append messages_file ("== " ^ label ^ "\n" ^ the_default "(none)" msg ^ "\n\n");
\<close>


section \<open>Templates with several original constants\<close>

class foo
class bar
instance nat :: foo ..
instance nat :: bar ..
instance int :: foo ..

consts
  op1 :: "'a::foo \<Rightarrow> 'a \<Rightarrow> 'a"
  op2 :: "'a::bar \<Rightarrow> 'a \<Rightarrow> 'a"
  p1 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  p2 :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  unit_el :: "'a::foo"

notation op1 (infixl \<open>\<oplus>\<close> 65)
notation op2 (infixl \<open>\<oplus>\<close> 65)
notation p1 (infixl \<open>\<odot>\<close> 65)
notation p2 (infixl \<open>\<odot>\<close> 65)
notation unit_el (\<open>\<one>\<close>)


section \<open>A concept borrowing symbols\<close>

concept 'a ad = add :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + top_el :: 'a + xop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  + yop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + mul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes ad_triv: "True"

context ad begin
notation add (infixl \<open>+\<close> 65)
notation top_el (\<open>\<one>\<close>)
notation xop (infixl \<open>\<oplus>\<close> 65)
notation yop (infixl \<open>\<odot>\<close> 65)
notation mul (infixl \<open>\<otimes>\<close> 70)
end

ML \<open>
val thy = \<^theory>;
val _ = check "both constants of \<oplus> displaced"
  (#originals (the (Concept_Notation.registration thy "_infix_oplus")) = [\<^const_name>\<open>op1\<close>, \<^const_name>\<open>op2\<close>]
   orelse #originals (the (Concept_Notation.registration thy "_infix_oplus")) = [\<^const_name>\<open>op2\<close>, \<^const_name>\<open>op1\<close>]);
\<close>


section \<open>Reading\<close>

ML \<open>
val ctxt = \<^context>;
(*no source: k\<^sub>\<emptyset> and the implicit form agree*)
val _ = check "m +\<^sub>\<emptyset> n" (reads ctxt "(m::nat) +\<^sub>\<emptyset> n" "Groups.plus (m::nat) n");
val _ = check "nested" (reads ctxt "(a::nat) +\<^sub>\<emptyset> b +\<^sub>\<emptyset> c + d" "Groups.plus (Groups.plus (Groups.plus (a::nat) b) c) d");
val _ = check "the section" (reads ctxt "foldr (+\<^sub>\<emptyset>) xs (0::nat)" "foldr Groups.plus xs (0::nat)");
val _ = check "no argument" (reads ctxt "(\<one>\<^sub>\<emptyset> :: int)" "(unit_el :: int)");
val _ = check "by type, one of two" (reads ctxt "(i::int) \<oplus>\<^sub>\<emptyset> j" "op1 (i::int) j");
val _ = check "the more specific" (reads ctxt "(m::nat) \<odot>\<^sub>\<emptyset> n" "p2 m n");
val _ = check "the more general where the other does not fit"
  (reads ctxt "(b::bool) \<odot>\<^sub>\<emptyset> c" "p1 (b::bool) c");
\<close>

context fixes R :: "nat ad" (structure)
begin

ML \<open>
val ctxt = \<^context>;
val R = Free ("R", \<^typ>\<open>nat ad\<close>);
val _ = check "the implicit form reads the source"
  (reads ctxt "(m::nat) + n" "ad.add R (m::nat) n");
val _ = check "k\<^sub>\<emptyset> reads the original" (reads ctxt "(m::nat) +\<^sub>\<emptyset> n" "Groups.plus (m::nat) n");
val _ = check "mixed" (reads ctxt "(m::nat) +\<^sub>\<emptyset> n + k" "ad.add R (Groups.plus (m::nat) n) k");
val _ = check "the section, under the source" (reads ctxt "foldr (+\<^sub>\<emptyset>) xs (0::nat)" "foldr Groups.plus xs (0::nat)");
val _ = check "no argument, under the source" (reads ctxt "(\<one>\<^sub>\<emptyset> :: nat)" "(unit_el :: nat)");
val _ = check "the bare no-argument symbol reads the source" (reads ctxt "(\<one>::nat)" "ad.top_el R");
(*the list's k\<^sub>\<emptyset> lines say what the form reads as: those of + and \<one> (read above), and
  those of \<oplus>, each original constant at its type*)
val listed = notation_list ctxt false;
val _ = check ("the line of +\<^sub>\<emptyset>: " ^ cat_lines listed) (member (op =) listed plus_line);
val _ = check ("the line of \<one>\<^sub>\<emptyset>, no infix: " ^ cat_lines listed)
  (member (op =) listed "\<open>\<one>\<^sub>\<emptyset>\<close>    ?'a  \<leadsto>  unit_el");
val _ = check ("the lines of \<oplus>\<^sub>\<emptyset>: " ^ cat_lines listed)
  (case find_index (equal "infixl \<open>\<oplus>\<^sub>\<emptyset>\<close> 65") listed of
    ~1 => false
  | i =>
      eq_set (op =) (take 2 (drop (i + 1) listed),
        ["  ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  op1", "  ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  op2"]));
val _ = check ("no line of \<otimes>\<^sub>\<emptyset>, which has no original constant: " ^ cat_lines listed)
  (not (exists (has "\<otimes>\<^sub>\<emptyset>") listed));
val _ = check "\<oplus>\<^sub>\<emptyset> at the type of op1" (reads ctxt "(x::'c::foo) \<oplus>\<^sub>\<emptyset> y" "op1 (x::'c::foo) y");
val _ = check "\<oplus>\<^sub>\<emptyset> at the type of op2" (reads ctxt "(x::'c::bar) \<oplus>\<^sub>\<emptyset> y" "op2 (x::'c::bar) y");
\<close>

end


section \<open>Messages (10.1)\<close>

ML \<open>
val ctxt = \<^context>;

val m1 = message (fn () => Syntax.read_term ctxt "x \<otimes>\<^sub>\<emptyset> y");
val _ = keep "no original" m1;
val _ = check "sentence 1: no original" (m1 = SOME
  "Notation \"\<otimes>\<^sub>\<emptyset>\" cannot be resolved: \"\<otimes>\" has no meaning without a structure");

val m2 = message (fn () => Syntax.read_term ctxt "x \<oplus>\<^sub>\<emptyset> y = z");
val _ = keep "B7, \<emptyset>" m2;
val _ = check "sentence 2: the type not determined" (m2 = SOME (
  "Ambiguous notation \"\<oplus>\<^sub>\<emptyset>\"\n" ^
  "Candidates:\n" ^
  "  op2  : ?'a::bar \<Rightarrow> ?'a \<Rightarrow> ?'a    (without a structure)\n" ^
  "  op1  : ?'a::foo \<Rightarrow> ?'a \<Rightarrow> ?'a    (without a structure)\n" ^
  "Please annotate an operand with its type"));

val m3 = message (fn () => Syntax.read_term ctxt "(b::bool) \<oplus>\<^sub>\<emptyset> c");
val _ = keep "A1, \<emptyset>" m3;
val _ = check "sentence 3: no candidate fits" (m3 = SOME (
  "Notation \"\<oplus>\<^sub>\<emptyset>\" cannot be resolved: no candidate fits its type \"bool \<Rightarrow> bool \<Rightarrow> bool\"\n" ^
  "Candidates:\n" ^
  "  op2  : ?'a::bar \<Rightarrow> ?'a \<Rightarrow> ?'a    (without a structure)\n" ^
  "  op1  : ?'a::foo \<Rightarrow> ?'a \<Rightarrow> ?'a    (without a structure)"));

val m4 = message (fn () => Syntax.read_term ctxt "(m::nat) \<oplus>\<^sub>\<emptyset> n");
val _ = keep "A2, \<emptyset>" m4;
val _ = check "sentence 4: none more specific" (m4 = SOME (
  "Ambiguous notation \"\<oplus>\<^sub>\<emptyset>\": the overloaded \"\<oplus>\" has multiple bindings that match the type \"nat \<Rightarrow> nat \<Rightarrow> nat\" of this occurrence, and none of them is more specific\n" ^
  "Candidates:\n" ^
  "  op2  : ?'a::bar \<Rightarrow> ?'a \<Rightarrow> ?'a    (without a structure)\n" ^
  "  op1  : ?'a::foo \<Rightarrow> ?'a \<Rightarrow> ?'a    (without a structure)\n" ^
  "Please write the intended term directly instead of the notation"));

(*a placeholder in Isabelle's own type error prints as written*)
val m5 = message (fn () => Syntax.read_term ctxt "True (x \<oplus>\<^sub>\<emptyset> y)");
val _ = keep "Isabelle's type error, \<emptyset>" m5;
val _ = check "the placeholder prints as k\<^sub>\<emptyset>" (has "x \<oplus>\<^sub>\<emptyset> y" (the_default "" m5));
\<close>


section \<open>Printing\<close>

ML \<open>
val ctxt = \<^context>;
val [m, n, a, b, c] = map (fn x => Free (x, \<^typ>\<open>nat\<close>)) ["m", "n", "a", "b", "c"];
val plus = Const (\<^const_name>\<open>plus\<close>, \<^typ>\<open>nat \<Rightarrow> nat \<Rightarrow> nat\<close>);
(*no source: the implicit form*)
val _ = prints ctxt "m + n" (plus $ m $ n);
(*several originals: the more specific reads back; the more general at nat prints by name*)
val _ = prints ctxt "m \<odot> n" (Const (\<^const_name>\<open>p2\<close>, \<^typ>\<open>nat \<Rightarrow> nat \<Rightarrow> nat\<close>) $ m $ n);
val _ = check "the more general at nat"
  (print ctxt (Const (\<^const_name>\<open>p1\<close>, \<^typ>\<open>nat \<Rightarrow> nat \<Rightarrow> nat\<close>) $ m $ n) = "p1 m n");
\<close>

context fixes R :: "nat ad" (structure)
begin

ML \<open>
val ctxt = \<^context>;
val R = Free ("R", \<^typ>\<open>nat ad\<close>);
val add = Const (\<^const_name>\<open>ad.add\<close>, \<^typ>\<open>nat ad \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat\<close>) $ R;
val _ = prints ctxt "m +\<^sub>\<emptyset> n" (plus $ m $ n);
val _ = prints ctxt "a +\<^sub>\<emptyset> b +\<^sub>\<emptyset> c" (plus $ (plus $ a $ b) $ c);
val _ = prints ctxt "a + b +\<^sub>\<emptyset> c" (plus $ (add $ a $ b) $ c);
val _ = prints ctxt "foldr (+\<^sub>\<emptyset>) xs 0"
  (Syntax.read_term ctxt "foldr Groups.plus xs (0::nat)");
(*several originals, one more specific: k\<^sub>\<emptyset>*)
val _ = prints ctxt "m \<odot>\<^sub>\<emptyset> n" (Const (\<^const_name>\<open>p2\<close>, \<^typ>\<open>nat \<Rightarrow> nat \<Rightarrow> nat\<close>) $ m $ n);
(*documents print the same form: no exception for the LaTeX mode*)
val _ = check "LaTeX mode: the same form"
  (case Print_Mode.setmp [Print_Mode.latex] (Syntax.uncheck_terms ctxt) [plus $ m $ n] of
    [t] => Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>concept_original\<close>) t
  | _ => false);
(*the two originals tie at nat: by name*)
val _ = check "a tie prints by name"
  (print ctxt (Const (\<^const_name>\<open>op1\<close>, \<^typ>\<open>nat \<Rightarrow> nat \<Rightarrow> nat\<close>) $ m $ n) = "op1 m n");
(*at int the source does not fit: the implicit form*)
val _ = prints ctxt "i \<oplus> j"
  (Const (\<^const_name>\<open>op1\<close>, \<^typ>\<open>int \<Rightarrow> int \<Rightarrow> int\<close>) $ Free ("i", \<^typ>\<open>int\<close>) $ Free ("j", \<^typ>\<open>int\<close>));
\<close>

end


section \<open>Names: \<open>inv\<^sub>\<emptyset>\<close> is \<open>CONST inv\<close>\<close>

concept 'a grp = inv :: "'a \<Rightarrow> 'a" + assumes grp_triv: "True"

consts QQ :: "prop"

ML \<open>
val ctxt0 = \<^context>;
val ctxt = Proof_Context.read_bracket [("P", SOME "('b \<Rightarrow> 'b) grp")] ctxt0;
val _ = check "the bare name reads the source"
  (reads ctxt "(inv (f::'b \<Rightarrow> 'b) :: 'b \<Rightarrow> 'b)" "grp.inv (P :: ('b \<Rightarrow> 'b) grp) f");
val _ = check "inv\<^sub>\<emptyset> reads the constant"
  (reads ctxt "inv\<^sub>\<emptyset> (f::'b \<Rightarrow> 'b)" "Hilbert_Choice.inv (f::'b \<Rightarrow> 'b)");
(*a name has no line of k\<^sub>\<emptyset>: its two rows only, the constant by its long name (8.7)*)
val _ = check ("the list with names: " ^ cat_lines (notation_list ctxt true))
  (notation_list ctxt true =
    ["inv",
     "  ('b \<Rightarrow> 'b) \<Rightarrow> 'b \<Rightarrow> 'b      \<leadsto>  grp.inv P",
     "  (?'a \<Rightarrow> ?'b) \<Rightarrow> ?'b \<Rightarrow> ?'a  \<leadsto>  Hilbert_Choice.inv"]);
val ([_], ctxt_fixed) = Proof_Context.add_fixes [(\<^binding>\<open>inv\<close>, NONE, NoSyn)] ctxt0;
val _ = check "a fixed variable does not hide it"
  (reads ctxt_fixed "inv\<^sub>\<emptyset> f" "CONST inv f" andalso
   (case head_of (Syntax.read_term ctxt_fixed "inv\<^sub>\<emptyset> f") of
     Const (c, _) => c = \<^const_name>\<open>inv_into\<close> | _ => false));
val _ = check "a bound variable does not hide it"
  (reads ctxt0 "\<lambda>inv. inv\<^sub>\<emptyset> x" "\<lambda>inv. CONST inv x");
val _ = check "a name of no concept" (reads ctxt0 "map\<^sub>\<emptyset> f xs" "List.map f xs");
val _ = check "no such constant: as CONST"
  (message (fn () => Syntax.read_term ctxt0 "foo\<^sub>\<emptyset>") =
    message (fn () => Syntax.read_term ctxt0 "CONST foo"));
val _ = check "a proposition"
  (Syntax.read_prop ctxt0 "PROP QQ\<^sub>\<emptyset>" aconv Syntax.read_prop ctxt0 "PROP CONST QQ");
val _ = check "nested" (reads ctxt0 "map\<^sub>\<emptyset> (inv\<^sub>\<emptyset> f) xs" "List.map (Hilbert_Choice.inv f) xs");
\<close>



section \<open>Lexical\<close>

ML \<open>
val ctxt = \<^context>;
val _ = check "x\<^sub>1 is an identifier"
  (case Syntax.read_term ctxt "x\<^sub>1" of Free (x, _) => x = "x\<^sub>1" | _ => false);
val _ = check "a space between the two symbols is an error"
  (is_some (message (fn () => Syntax.read_term ctxt "(m::nat) +\<^sub> \<emptyset> n")));
\<close>


section \<open>Entries that do not mention the structure (P4; 6.6 R4)\<close>

concept 'a pl = pl_el :: 'a + assumes pl_triv: "True"

context pl begin
notation plus (infixl \<open>+\<close> 65)
ML \<open>
val ctxt = \<^context>;
val _ = check "the block's entry is plus" (reads ctxt "(m::nat) + n" "Groups.plus (m::nat) n");
val _ = check "k\<^sub>\<emptyset> in the block" (reads ctxt "(m::nat) +\<^sub>\<emptyset> n" "Groups.plus (m::nat) n");
val _ = check "the list's line of +\<^sub>\<emptyset> in the block" (member (op =) (notation_list ctxt false) plus_line);
\<close>
end

concept 'a pf = pf_el :: 'a + assumes pf_triv: "True"

context pf begin
definition foo :: "'b \<Rightarrow> 'c \<Rightarrow> 'c" where "foo x y = y"
notation foo (infixl \<open>+\<close> 65)
ML \<open>
val ctxt = \<^context>;
val _ = check "the block's foo" (reads ctxt "(m::nat) + n" "pf.foo (m::nat) n");
val _ = check "k\<^sub>\<emptyset>: plus" (reads ctxt "(m::nat) +\<^sub>\<emptyset> n" "Groups.plus (m::nat) n");
val _ = check "the list's line of +\<^sub>\<emptyset>: plus" (member (op =) (notation_list ctxt false) plus_line);
\<close>
end

text \<open>The entry of \<open>pl\<close> gives a row without a structure: it offers no \<open>m +\<^bsub>?R\<^esub> n\<close>, here or where
  \<open>k\<^sub>\<emptyset>\<close> is withheld (the glued \<open>+\<^sub>\<close> below).\<close>

lemma fixes R :: "nat ad" (structure) and P :: "nat pl" (structure) shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = prints ctxt "m +\<^sub>\<emptyset> n" (plus $ m $ n);
  \<close>
  show ?thesis ..
qed


section \<open>Glued delimiters of other libraries (6.4 "打印" step 3)\<close>

consts
  glue1 :: "'a \<Rightarrow> 'b \<Rightarrow> 'a \<Rightarrow> 'a"
  glue2 :: "'a \<Rightarrow> 'b \<Rightarrow> 'a \<Rightarrow> 'a"
  glue3 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

ML \<open>
val K = Free ("K", \<^typ>\<open>nat ad\<close>);
val add_K = Const (\<^const_name>\<open>ad.add\<close>, \<^typ>\<open>nat ad \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat\<close>) $ K;
\<close>

context fixes R :: "nat ad" (structure) and K :: "nat ad"
begin

ML \<open>
val ctxt = \<^context>;
val _ = prints ctxt "m +\<^sub>\<emptyset> n" (plus $ m $ n);
val _ = prints ctxt "m +\<^bsub>K\<^esub> n" (add_K $ m $ n);
\<close>

end

context fixes R :: "nat ad" (structure) and K :: "nat ad"
begin

notation glue1 (\<open>(_ +\<^bsub>_\<^esub> _)\<close> [65, 0, 66] 65)

ML \<open>
val ctxt = \<^context>;
val _ = prints ctxt "m +\<^sub>\<emptyset> n" (plus $ m $ n);
(*the symbol's written structure is not offered; the next form that reads back is the name's*)
val _ = prints ctxt "add\<^bsub>K\<^esub> m n" (add_K $ m $ n);
val _ = check "+\<^bsub> glued: the list's line of +\<^sub>\<emptyset>" (member (op =) (notation_list ctxt false) plus_line);
\<close>

(*notation of a global constant here is global: taken back for the next part*)
no_notation glue1 (\<open>(_ +\<^bsub>_\<^esub> _)\<close> [65, 0, 66] 65)

end

context fixes R :: "nat ad" (structure) and K :: "nat ad"
begin

notation glue2 (\<open>(_ +\<^sub>_ _)\<close> [65, 1000, 66] 65)

ML \<open>
val ctxt = \<^context>;
val _ = check "+\<^sub> glued: no \<emptyset> index" (print ctxt (plus $ m $ n) = "plus m n");
val _ = check "+\<^sub> glued: + listed, no line of +\<^sub>\<emptyset>"
  (let val listed = notation_list ctxt false in
    member (op =) listed "infixl \<open>+\<close> 65" andalso not (exists (has "+\<^sub>\<emptyset>") listed)
  end);
val _ = prints ctxt "m +\<^bsub>K\<^esub> n" (add_K $ m $ n);
\<close>

(*notation of a global constant here is global: taken back for the next part*)
no_notation glue2 (\<open>(_ +\<^sub>_ _)\<close> [65, 1000, 66] 65)

end

context fixes R :: "nat ad" (structure) and K :: "nat ad"
begin

notation glue3 (\<open>(_ +\<^sub>\<emptyset> _)\<close> [65, 66] 65)

ML \<open>
val ctxt = \<^context>;
val _ = check "+\<^sub>\<emptyset> glued: no \<emptyset> index" (print ctxt (plus $ m $ n) = "plus m n");
val _ = check "+\<^sub>\<emptyset> glued: + listed, no line of +\<^sub>\<emptyset>"
  (let val listed = notation_list ctxt false in
    member (op =) listed "infixl \<open>+\<close> 65" andalso not (exists (has "+\<^sub>\<emptyset>") listed)
  end);
\<close>

(*notation of a global constant here is global: taken back for the next part*)
no_notation glue3 (\<open>(_ +\<^sub>\<emptyset> _)\<close> [65, 66] 65)

end


section \<open>An explicit form without copies in Isabelle's own type error\<close>

concept 'a act = aop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes act_triv: "True"

context act begin
definition lact :: "'b \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<oslash>\<close> 70) where "lact c x = x"
definition ract :: "'a \<Rightarrow> 'b \<Rightarrow> 'a" (infixl \<open>\<oslash>\<close> 70) where "ract x c = x"
end

ML \<open>
val ([_], ctxt) = Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a act\<close>, NoSyn)] \<^context>;
val e = message (fn () => Syntax.read_term ctxt "True (x \<oslash>\<^bsub>G\<^esub> y)");
val _ = keep "a written structure by type, in Isabelle's type error" e;
val _ = check "by type: the structure printed" (has "x \<oslash>\<^bsub>G\<^esub> y" (the_default "" e));
(*k\<^bsub>C K\<^esub>: the placeholder prints C K, and the message quotes it, as written*)
val e2 = message (fn () => Syntax.read_term ctxt "True (x \<oslash>\<^bsub>act G\<^esub> y)");
val _ = keep "C K, in Isabelle's type error" e2;
val _ = check "C K: printed as written" (has "x \<oslash>\<^bsub>act G\<^esub> y" (the_default "" e2));
val e3 = message (fn () => Syntax.read_term ctxt "(x::'a) \<oslash>\<^bsub>act G\<^esub> (y::'a)");
val _ = keep "C K, A2" e3;
val _ = check "C K: the message quotes it as written"
  (has "Ambiguous notation \"\<oslash>\<^bsub>act G\<^esub>\"" (the_default "" e3));
(*a placeholder inside a written structure: the message prints it as written*)
val ([_], ctxt_g) = Proof_Context.add_fixes [(\<^binding>\<open>g\<close>, SOME \<^typ>\<open>nat \<Rightarrow> 'a act\<close>, NoSyn)] ctxt;
val e4 = Exn.result (fn () => Syntax.read_term ctxt_g "(x::'a) \<oslash>\<^bsub>g (a \<oslash>\<^bsub>H\<^esub> b)\<^esub> (y::'a)") ();
val _ = keep "a placeholder inside a written structure"
  (case e4 of Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)) | _ => NONE);
val _ = check "nested: an error, not an exception"
  (case e4 of
    Exn.Exn (ERROR msg) =>
      has "Ambiguous notation \"\<oslash>\<^bsub>g (a \<oslash>\<^bsub>H\<^esub> b)\<^esub>\"" (Protocol_Message.clean_output msg)
  | _ => false);
(*a placeholder inside a written structure, in a message of reading: printed as written*)
val ([_], ctxt_m) = Proof_Context.add_fixes [(\<^binding>\<open>m\<close>, SOME \<^typ>\<open>'b \<Rightarrow> 'a ad\<close>, NoSyn)] ctxt;
val _ = check "a placeholder in the structure, by type: printed as written"
  (message (fn () => Syntax.read_term ctxt_m "x \<oslash>\<^bsub>m (a \<oslash>\<^bsub>act G\<^esub> b)\<^esub> y") =
    SOME ("Notation \"\<oslash>\<^bsub>m (a \<oslash>\<^bsub>act G\<^esub> b)\<^esub>\" cannot be resolved: " ^
      "no concept with the type \"'a ad\" of \"m (a \<oslash>\<^bsub>act G\<^esub> b)\" provides \"\<oslash>\""));
val _ = check "a placeholder in the structure of C K: printed as written"
  (message (fn () => Syntax.read_term ctxt_m "x \<oslash>\<^bsub>ad (m (a \<oslash>\<^bsub>H\<^esub> b))\<^esub> y") =
    SOME ("Notation \"\<oslash>\<^bsub>ad (m (a \<oslash>\<^bsub>H\<^esub> b))\<^esub>\" cannot be resolved: " ^
      "\"ad\" does not provide \"\<oslash>\""));
\<close>

context fixes G :: "'a act" (structure)
begin

ML \<open>
val e = message (fn () => Syntax.read_term \<^context> "True (x \<oslash>\<^bsub>G\<^esub> y)");
val _ = keep "a written structure of a source, in Isabelle's type error" e;
val _ = check "a source: the structure printed" (has "x \<oslash>\<^bsub>G\<^esub> y" (the_default "" e));
\<close>

end


section \<open>The rank of \<open>k\<^sub>\<emptyset>\<close> (6.4 "打印" step 3 (二))\<close>

concept 'a mo = op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes mo_triv: "True"

concept_instance zi: mo
  where op = "(+) :: int \<Rightarrow> int \<Rightarrow> int" (transparent)
  done

context zi begin
notation plus (infixl \<open>+\<close> 65)
end

ML \<open>
val ([_], ctxt_M) = Proof_Context.add_fixes [(\<^binding>\<open>M\<close>, SOME \<^typ>\<open>'a mo\<close>, NoSyn)] \<^context>;
val _ = check "C K whose C lacks a symbol: the symbol quoted"
  (message (fn () => Syntax.read_term ctxt_M "x \<oslash>\<^bsub>mo M\<^esub> y") =
    SOME "Notation \"\<oslash>\<^bsub>mo M\<^esub>\" cannot be resolved: \"mo\" does not provide \"\<oslash>\"");
\<close>

ML \<open>
val [i, j] = map (fn x => Free (x, \<^typ>\<open>int\<close>)) ["i", "j"];
val plus_int = Const (\<^const_name>\<open>plus\<close>, \<^typ>\<open>int \<Rightarrow> int \<Rightarrow> int\<close>);
\<close>

text \<open>\<open>zi\<close> is no source: \<open>k\<^sub>\<emptyset>\<close> before \<open>i +\<^bsub>zi\<^esub> j\<close>.\<close>

lemma fixes R :: "int ad" (structure) shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "the bare form reads the source" (reads ctxt "(i::int) + j" "ad.add R (i::int) j");
    val _ = check "the instance's form reads plus" (reads ctxt "(i::int) +\<^bsub>zi\<^esub> j" "Groups.plus (i::int) j");
    val _ = prints ctxt "i +\<^sub>\<emptyset> j" (plus_int $ i $ j);
  \<close>
  show ?thesis ..
qed

text \<open>\<open>zi\<close> a source after \<open>R\<close>: \<open>i +\<^bsub>zi\<^esub> j\<close> is of the first group, before \<open>k\<^sub>\<emptyset>\<close>.\<close>

lemma fixes R :: "int ad" (structure) structure "zi" :: "int mo" shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "the bare form reads the first source" (reads ctxt "(i::int) + j" "ad.add R (i::int) j");
    val _ = prints ctxt "i +\<^bsub>zi\<^esub> j" (plus_int $ i $ j);
  \<close>
  show ?thesis ..
qed


section \<open>Without the bundle (last: its syntax declarations are global)\<close>

context
begin

unbundle no concept_name_subscript_syntax

ML \<open>
val ctxt = \<^context>;
val _ = check "without the bundle, no inv\<^sub>\<emptyset>" (is_some (message (fn () => Syntax.read_term ctxt "inv\<^sub>\<emptyset> f")));
val _ = check "without the bundle, CONST as before" (can (Syntax.read_term ctxt) "CONST inv f");
\<close>

end

end
