theory Placeholder_Test
  imports Concept.Concept
begin

text \<open>Occurrences with several candidates: placeholders, the temporary placeholder check at stage
  \<open>-1\<close>, the decision rule E2 and the messages B7, A1, A2 (notation plan 6.4 "占位", 6.6 R4, 6.7
  E1 (a), (d), E2; texts in 10.1).  Every failed check fails the build.\<close>

ML \<open>
fun check name b = if b then () else error ("Placeholder_Test: failed: " ^ name);

fun symbol concept name mx thy =
  let
    val {term, ...} =
      the (find_first (fn e: Concept_Notation.own => #key e = name)
        (Concept_Notation.own_entries thy concept));
  in
    Concept_Notation.declare_notation {concept = concept, name = name, term = term, mixfix = mx} thy
  end;

fun infixl_ s p = Infixl (Input.string s, p, Position.no_range);

fun reads ctxt s expected = Syntax.read_term ctxt s aconv Syntax.read_term ctxt expected;

fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));

(*the messages, kept in a file to be read*)
val messages_file = \<^master_dir> + \<^path>\<open>placeholder_test.out\<close>;
val _ = File.write messages_file "";
fun keep label msg = File.append messages_file ("== " ^ label ^ "\n" ^ the_default "(none)" msg ^ "\n\n");
\<close>

concept 'a magma = mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes closed: "True"

setup \<open>symbol \<^const_name>\<open>magma\<close> "mult" (infixl_ "*" 70)\<close>

context magma
begin

ML \<open>
val ctxt = \<^context>;
(*the original constant times competes with the block's operation*)
val _ = check "a typed operand decides for the block"
  (reads ctxt "(x::'a) * y" "magma.mult \<S> x y");
val _ = check "nat decides for the original constant"
  (reads ctxt "(m::nat) * n" "times (m::nat) n");
val _ = check "both in one term"
  (reads ctxt "(x::'a) * y = x \<and> (m::nat) * n = m"
    "magma.mult \<S> x y = x \<and> times (m::nat) n = m");
val _ = check "through a variable"
  (reads ctxt "x * y = z \<and> (z::'a) = z" "magma.mult \<S> x y = z \<and> z = z");
val _ = check "the section, typed by its use"
  (reads ctxt "foldr (*) xs (z::'a)" "foldr (magma.mult \<S>) xs z");

val untyped = message (fn () => Syntax.read_term ctxt "x * y = z");
val _ = keep "B7: untyped" untyped;
val _ = check "B7: untyped operands" (untyped = SOME (
    "Ambiguous notation \"*\"\n" ^
    "Candidates:\n" ^
    "  magma.mult \<S>  : 'a \<Rightarrow> 'a \<Rightarrow> 'a              (from \"magma \<S>\")\n" ^
    "  times         : ?'a::times \<Rightarrow> ?'a \<Rightarrow> ?'a    (without a structure)\n" ^
    "Please annotate an operand with its type"));
val no_fit = message (fn () => Syntax.read_term ctxt "(a::bool) * b");
val _ = keep "A1: bool" no_fit;
val _ = check "A1: no candidate fits bool" (no_fit = SOME (
    "Notation \"*\" cannot be resolved: no candidate fits its type \"bool \<Rightarrow> bool \<Rightarrow> bool\"\n" ^
    "Candidates:\n" ^
    "  magma.mult \<S>  : 'a \<Rightarrow> 'a \<Rightarrow> 'a              (from \"magma \<S>\")\n" ^
    "  times         : ?'a::times \<Rightarrow> ?'a \<Rightarrow> ?'a    (without a structure)"));

(*E1 (d): only whether the types fit*)
val _ = check "the trial reading accepts what types do not decide"
  (can (Syntax.check_term (Concept_Notation.type_fit_reading ctxt))
    (Syntax.parse_term ctxt "x * y = y * x"));
val _ = check "the trial reading still refuses what fits no candidate"
  (not (can (Syntax.check_term (Concept_Notation.type_fit_reading ctxt))
    (Syntax.parse_term ctxt "(a::bool) * b")));

(*an error of Isabelle's own while a placeholder is in the term*)
val stock = message (fn () => Syntax.read_term ctxt "True (x * y)");
val _ = keep "a type error of Isabelle" stock;
val _ = check "Isabelle's own type error" (is_some stock);
\<close>

end


section \<open>Several entries of one table on one symbol (R4, A2)\<close>

concept 'a act = op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes trivial: "True"

setup \<open>symbol \<^const_name>\<open>act\<close> "op" (infixl_ "\<otimes>" 70)\<close>

context act
begin

definition scale :: "'b \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<otimes>\<close> 70) where "scale c x = x"

ML \<open>
val ctxt = \<^context>;
(*a definition whose right-hand side does not use the structure does not take it*)
val _ = check "the more specific pattern first" (reads ctxt "(x::'a) \<otimes> y" "act.op \<S> x y");
val _ = check "the other pattern by type" (reads ctxt "(c::nat) \<otimes> (y::'a)" "act.scale (c::nat) (y::'a)");
\<close>

definition lact :: "'b \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<oslash>\<close> 70) where "lact c x = x"
definition ract :: "'a \<Rightarrow> 'b \<Rightarrow> 'a" (infixl \<open>\<oslash>\<close> 70) where "ract x c = x"

ML \<open>
val ctxt = \<^context>;
val _ = check "lact by type" (reads ctxt "(c::nat) \<oslash> (y::'a)" "act.lact (c::nat) (y::'a)");
val _ = check "ract by type" (reads ctxt "(x::'a) \<oslash> (c::nat)" "act.ract (x::'a) (c::nat)");
val a2 = message (fn () => Syntax.read_term ctxt "(x::'a) \<oslash> (y::'a)");
val _ = keep "A2" a2;
val _ = check "A2: none more specific" (a2 = SOME (
    "Ambiguous notation \"\<oslash>\": the overloaded \"\<oslash>\" has multiple bindings that match the type \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" of this occurrence, and none of them is more specific\n" ^
    "Candidates:\n" ^
    "  act.ract  : 'a \<Rightarrow> ?'b \<Rightarrow> 'a    (from \"act \<S>\")\n" ^
    "  act.lact  : ?'b \<Rightarrow> 'a \<Rightarrow> 'a    (from \"act \<S>\")\n" ^
    "Please write the intended term directly instead of the notation"));
val a2w = message (fn () => Syntax.read_term ctxt "(x::'a) \<oslash>\<^bsub>\<S>\<^esub> (y::'a)");
val _ = keep "A2, a structure written" a2w;
val _ = check "A2, a structure written: the first line quotes it, the reason quotes the key"
  (Option.map (hd o split_lines) a2w = SOME
    "Ambiguous notation \"\<oslash>\<^bsub>\<S>\<^esub>\": the overloaded \"\<oslash>\" has multiple bindings that match the type \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" of this occurrence, and none of them is more specific");
\<close>

end

section \<open>Deciding at the type where each other candidate reads (E2)\<close>

text \<open>The new variables of the anti-unifier carry no class but \<open>concept\<close>; a candidate is decided
  where every other one reads the same or loses to an earlier candidate at the type where it reads.\<close>

ML \<open>
fun begins prefix msg = (case msg of SOME m => String.isPrefix prefix m | NONE => false);
val no_candidate = "Notation \"+\" cannot be resolved: no candidate fits its type";
\<close>

concept 'a sa = sadd :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes sa_triv: "True"
context sa begin
notation sadd (infixl \<open>+\<close> 65)
end

concept 'a sf = sf_el :: 'a + assumes sf_triv: "True"
context sf begin
definition sfoo :: "'b \<Rightarrow> 'c::plus \<Rightarrow> 'c" where "sfoo x y = y"
notation sfoo (infixl \<open>+\<close> 65)
ML \<open>
val ctxt = \<^context>;
(*the block's entry comes first and reads wherever plus reads*)
val _ = check "a class on the entry's own variable" (reads ctxt "(m::nat) + n" "sf.sfoo (m::nat) n");
val _ = check "an operand outside that class"
  (begins (no_candidate ^ " \"nat \<Rightarrow> bool \<Rightarrow> bool\"")
    (message (fn () => Syntax.read_term ctxt "(m::nat) + (b::bool)")));
\<close>
end

concept 'a sx = sop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes sx_triv: "True"
context sx begin
notation sop (infixl \<open>\<circledast>\<close> 70)
end

context fixes R :: "nat sa" (structure)
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "nat and plus: an operand outside both"
  (begins (no_candidate ^ " \"bool \<Rightarrow> bool \<Rightarrow> bool\"")
    (message (fn () => Syntax.read_term ctxt "(b::bool) + c")));
\<close>
end

context fixes R :: "'a sa" (structure)
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "'a and plus: A1"
  (begins no_candidate (message (fn () => Syntax.read_term ctxt "(b::bool) + c")));
\<close>
end

context fixes R :: "bool sa" (structure)
begin
ML \<open>
val ctxt = \<^context>;
val R = Free ("R", \<^typ>\<open>bool sa\<close>);
val _ = check "bool: the source" (reads ctxt "(b::bool) + c" "sa.sadd R (b::bool) c");
val _ = check "nat: plus" (reads ctxt "(m::nat) + n" "Groups.plus (m::nat) n");
val _ = check "bool and plus: A1"
  (begins no_candidate (message (fn () => Syntax.read_term ctxt "(s::bool list) + t")));
\<close>
end

context fixes A :: "nat sx" (structure) and B :: "int sx" (structure)
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "nat and int: A1"
  (begins "Notation \"\<circledast>\" cannot be resolved: no candidate fits its type"
    (message (fn () => Syntax.read_term ctxt "(b::bool) \<circledast> d")));
val _ = check "nat and int: the first source" (reads ctxt "(m::nat) \<circledast> n" "sx.sop A (m::nat) n");
val _ = check "nat and int: the type not determined"
  (begins "Ambiguous notation \"\<circledast>\"\n" (message (fn () => Syntax.read_term ctxt "x \<circledast> y")));
\<close>
end

definition rop :: "'a::linordered_idom \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<boxplus>\<close> 65) where "rop x y = x"

concept 'a sr = srop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes sr_triv: "True"
context sr begin
notation srop (infixl \<open>\<boxplus>\<close> 65)
end

context fixes R :: "nat sr" (structure)
begin
ML \<open>
val ctxt = \<^context>;
val R = Free ("R", \<^typ>\<open>nat sr\<close>);
val _ = check "nat and linordered_idom: an operand outside both"
  (begins "Notation \"\<boxplus>\" cannot be resolved: no candidate fits its type \"bool \<Rightarrow> bool \<Rightarrow> bool\""
    (message (fn () => Syntax.read_term ctxt "(b::bool) \<boxplus> c")));
val _ = check "nat: the source" (reads ctxt "(m::nat) \<boxplus> n" "sr.srop R (m::nat) n");
val _ = check "int: the original" (reads ctxt "(i::int) \<boxplus> j" "rop (i::int) j");
val _ = check "nat and linordered_idom: the type not determined"
  (begins "Ambiguous notation \"\<boxplus>\"\n" (message (fn () => Syntax.read_term ctxt "x \<boxplus> y")));
\<close>
end

context fixes R :: "int sr" (structure)
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "int and linordered_idom: an operand outside both"
  (begins "Notation \"\<boxplus>\" cannot be resolved: no candidate fits its type \"bool \<Rightarrow> bool \<Rightarrow> bool\""
    (message (fn () => Syntax.read_term ctxt "(b::bool) \<boxplus> c")));
\<close>
end

text \<open>Where \<open>g2\<close> reads, the block's \<open>g1\<close> reads too: its classes \<open>{plus,zero}\<close> are asked at that type.\<close>

definition g2 :: "'a::{plus,one} \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<boxtimes>\<close> 65) where "g2 x y = x + y"

concept 'a sg = sg_el :: 'a + assumes sg_triv: "True"
context sg begin
definition g1 :: "'b \<Rightarrow> 'c::{plus,zero} \<Rightarrow> 'c" where "g1 x y = y"
notation g1 (infixl \<open>\<boxtimes>\<close> 65)
ML \<open>
val ctxt = \<^context>;
val _ = check "asked where the other reads"
  (Syntax.read_prop ctxt "(m::nat) \<boxtimes> n = k \<and> n = 0" aconv
    Syntax.read_prop ctxt "sg.g1 (m::nat) n = k \<and> n = 0");
\<close>
end

text \<open>An operand that is a type constructor over a type without a class yet: where \<open>minus\<close> reads,
  that type is in \<open>type\<close>, so the block's \<open>h1\<close> reads there too.\<close>

concept 'a sh = sh_el :: 'a + assumes sh_triv: "True"
context sh begin
definition h1 :: "'b \<Rightarrow> 'c::ord \<Rightarrow> 'c" where "h1 x y = y"
notation h1 (infixl \<open>-\<close> 65)
ML \<open>
val ctxt = \<^context>;
val _ = check "a set of a type not yet known" (reads ctxt "x - (A :: _ set)" "sh.h1 x (A :: _ set)");
val _ = check "a set of nat" (reads ctxt "x - (A :: nat set)" "sh.h1 x (A :: nat set)");
\<close>
end

section \<open>Examining together (E2)\<close>

text \<open>Two placeholders share a type: only \<open>int\<close> fits both.\<close>

context fixes R :: "nat sr" (structure) and A :: "bool sx" (structure) and B :: "int sx" (structure)
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "one combination fits"
  (reads ctxt "(x \<boxplus> y) \<circledast> z" "sx.sop B (rop x y) z");
val _ = check "one combination fits, the other way round"
  (reads ctxt "z \<circledast> (x \<boxplus> y)" "sx.sop B z (rop x y)");
fun check_batch c ss = Syntax.check_terms c (map (Syntax.parse_term c) ss);
(*also where each term is a statement of its own: they share the placeholders and their decision*)
val _ = [ctxt, Concept_Notation.separate_statements ctxt] |> List.app (fn c =>
  (check "one combination fits, across a batch"
    (ListPair.allEq (op aconv)
      (check_batch c ["x \<boxplus> y = w", "w \<circledast> z = w"], check_batch ctxt ["rop x y = w", "sx.sop B w z = w"]));
   check "one combination fits, across a batch, reversed"
    (ListPair.allEq (op aconv)
      (check_batch c ["w \<circledast> z = w", "x \<boxplus> y = w"], check_batch ctxt ["sx.sop B w z = w", "rop x y = w"]))));
\<close>
end

text \<open>Two combinations fit with different readings: both stay errors.\<close>

context fixes A :: "nat sx" (structure) and B :: "int sx" (structure) and R :: "nat sr" (structure)
begin
ML \<open>
val ctxt = \<^context>;
val m = message (fn () => Syntax.read_term ctxt "(x \<boxplus> y) \<circledast> z");
val _ = check "two combinations: still ambiguous"
  (begins "Ambiguous notation" m andalso
    String.isSubstring "\<boxplus>" (the m) andalso String.isSubstring "\<circledast>" (the m));
val _ = check "two combinations: the trial reading accepts it"
  (can (Syntax.check_term (Concept_Notation.type_fit_reading ctxt))
    (Syntax.parse_term ctxt "(x \<boxplus> y) \<circledast> z"));
\<close>
end

text \<open>No combination fits: the errors as before, and the trial reading refuses it.\<close>

context fixes R :: "nat sr" (structure) and A :: "bool sx" (structure) and C :: "nat set sx" (structure)
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "no combination: an error"
  (is_some (message (fn () => Syntax.read_term ctxt "(x \<boxplus> y) \<circledast> z")));
val _ = check "no combination: the trial reading refuses it"
  (not (can (Syntax.check_term (Concept_Notation.type_fit_reading ctxt))
    (Syntax.parse_term ctxt "(x \<boxplus> y) \<circledast> z")));
\<close>
end

section \<open>A single candidate that drops or repeats an argument (5.3 d)\<close>

concept 'a base_op = elems :: "'a set"
concept 'a relation_op = compare_op :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<lhd>\<close> 50)
concept 'a first_op = "'a base_op" + r: "'a relation_op"
  where compare_op = "\<lambda>x y. x \<in> elems"
concept 'a twice_op = "'a base_op" + r: "'a relation_op"
  where compare_op = "\<lambda>x y. x = y \<and> y \<in> elems"

context first_op begin
definition plain_op :: "nat \<Rightarrow> nat" where "plain_op x = x"
end

consts wrap_op :: "nat \<Rightarrow> nat base_op"

ML \<open>
local
  val ctxt = \<^context>;
  fun read src = Syntax.read_term ctxt (Syntax.implode_input src);
  fun bad src =
    let val msg = message (fn () => read src) in
      check (Input.string_of src ^ ": " ^ the_default "accepted" msg)
        (begins "Type unification failed" msg andalso
          not (String.isSubstring "_concept_placeholder" (the msg)))
    end;
  fun same src expected =
    check (Input.string_of src) (read src aconv read expected);
  (*Between notation and inference y still occurs once. Only the non-linear
    readings have a placeholder.*)
  fun before_inference src expected =
    let
      val seen = Unsynchronized.ref NONE;
      fun observe _ ts =
        (seen := SOME (Term.fold_aterms (fn Free ("y", _) => Integer.add 1 | _ => I)
           (hd ts) 0, not (null (Term.add_vars (hd ts) []))); ts);
      val ctxt' = Context.proof_map (Syntax_Phases.term_check ~199 "observe" observe) ctxt;
      val _ = Syntax.read_term ctxt' (Syntax.implode_input src);
    in check (Input.string_of src) (! seen = SOME (1, expected)) end;
in
  val _ = before_inference \<open>x \<lhd>\<^bsub>first_op (G::nat base_op)\<^esub> y\<close> true;
  val _ = before_inference \<open>x \<lhd>\<^bsub>twice_op (G::nat base_op)\<^esub> y\<close> true;
  val _ = before_inference \<open>x \<lhd>\<^bsub>relation_op (G::nat relation_op)\<^esub> y\<close> false;
  val _ = before_inference \<open>plain_op\<^bsub>wrap_op y\<^esub> 0\<close> true;
  val _ = bad \<open>(0::nat) \<lhd>\<^bsub>first_op (G::nat base_op)\<^esub> True\<close>;
  val _ = bad \<open>first_op (G::nat base_op) \<lbrakk>structure\<rbrakk> \<and> ((0::nat) \<lhd> Suc True)\<close>;
  val _ = bad \<open>plain_op\<^bsub>first_op (wrap_op True)\<^esub> 0\<close>;
  val _ = bad \<open>plain_op\<^bsub>first_op (wrap_op x)\<^esub> 0 = 0 \<and> x\<close>;
  val _ = bad \<open>plain_op\<^bsub>G\<^esub> 0 = 0 \<and> G\<close>;
  val _ = bad \<open>first_op (G::nat base_op) \<lbrakk>structure\<rbrakk> \<and> plain_op\<^bsub>(G::bool base_op)\<^esub> 0 = 0\<close>;
  val _ = same \<open>(0::nat) \<lhd>\<^bsub>first_op (G::nat base_op)\<^esub> y \<and> y = y\<close>
    \<open>0 \<in> base_op.elems (G::nat base_op) \<and> (y::nat) = y\<close>;
  val _ = same \<open>plain_op\<^bsub>wrap_op x\<^esub> 0 = 0 \<and> x = x\<close>
    \<open>first_op.plain_op 0 = 0 \<and> (x::nat) = x\<close>;
  val _ = same \<open>\<lambda>y. (0::nat) \<lhd>\<^bsub>first_op (G::nat base_op)\<^esub> y\<close>
    \<open>\<lambda>y::nat. 0 \<in> base_op.elems (G::nat base_op)\<close>;
  val _ = same \<open>x \<lhd>\<^bsub>twice_op (G::nat base_op)\<^esub> y\<close>
    \<open>x = y \<and> y \<in> base_op.elems (G::nat base_op)\<close>;
  val _ = same \<open>first_op (G::nat base_op) \<lbrakk>structure\<rbrakk> \<and> x \<lhd> y \<and> y = y\<close>
    \<open>first_op (G::nat base_op) \<and> x \<in> base_op.elems G \<and> (y::nat) = y\<close>;
  val _ = check "a pattern is reduced after checking the unused operand"
    (Proof_Context.read_term_pattern ctxt (Syntax.implode_input
       \<open>x \<lhd>\<^bsub>first_op (G::nat base_op)\<^esub> ?y\<close>) aconv
     read \<open>x \<in> base_op.elems (G::nat base_op)\<close>);
  val _ = check "ambiguity in a discarded operand is still reported"
    (begins "Ambiguous notation" (message (fn () => read
      \<open>x \<lhd>\<^bsub>first_op (G::bool base_op)\<^esub> (p \<lhd>\<^bsub>G\<^esub> q)\<close>)));
end;
\<close>

concept 'a child_op = "'a base_op" + witness_op :: 'a

ML \<open>
local
  val src = Syntax.implode_input \<open>first_op (G::nat base_op) \<lbrakk>structure\<rbrakk> \<and>
    plain_op\<^bsub>child_op.base_op G\<^esub> 0 = 0\<close>;
  val (_, fixed) = Proof_Context.add_fixes
    [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>nat base_op\<close>, NoSyn)] \<^context>;
in
  val _ = check "the view in a discarded subscript types G"
    (Syntax.read_term \<^context> src aconv Syntax.read_term \<^context> (Syntax.implode_input
      \<open>first_op (child_op.base_op (G::nat child_op)) \<and> first_op.plain_op 0 = 0\<close>));
  val _ = check "a mismatching view on a fixed structure is an ordinary type error"
    (begins "Type unification failed" (message (fn () => Syntax.read_term fixed src)));
end;
\<close>

end
