theory Print_Test
  imports Concept.Concept
begin

text \<open>Printing: operations fold back into notation written without a structure, when reading
  that notation here at the operation's own type gives the operation (notation plan 6.4 "打印"
  step 2, 6.8 P1.1, P1.2, P1.4).  Every printed text is read back.  Every failed check fails the
  build.\<close>

ML \<open>
fun check name b = if b then () else error ("Print_Test: failed: " ^ name);

fun symbol concept name mx thy =
  let
    val {term, ...} =
      the (find_first (fn e: Concept_Notation.own => #key e = name)
        (Concept_Notation.own_entries thy concept));
  in
    Concept_Notation.declare_notation {concept = concept, name = name, term = term, mixfix = mx} thy
  end;

fun infixl_ s p = Infixl (Input.string s, p, Position.no_range);

fun print ctxt t = Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term ctxt) t);

(*t prints as s, and s reads back as t*)
fun prints ctxt s t =
  let val printed = print ctxt t in
    check ("prints " ^ quote s ^ ", got " ^ quote printed) (printed = s);
    (*read back with the types the variables have: what G1 asks for*)
    check ("reads back " ^ quote s) (Syntax.read_term (Variable.declare_term t ctxt) s aconv t)
  end;
\<close>

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"

setup \<open>
  symbol \<^const_name>\<open>monoid\<close> "mult" (infixl_ "*" 70)
  #> symbol \<^const_name>\<open>monoid\<close> "one" (Mixfix.mixfix "\<one>")
\<close>

context monoid
begin

ML \<open>
val ctxt = \<^context>;
val S = Free ("\<S>", \<^typ>\<open>'a monoid\<close>);
val x = Free ("x", \<^typ>\<open>'a\<close>);
val y = Free ("y", \<^typ>\<open>'a\<close>);
val mult = Const (\<^const_name>\<open>monoid.mult\<close>, \<^typ>\<open>'a monoid \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $ S;
val one = Const (\<^const_name>\<open>monoid.one\<close>, \<^typ>\<open>'a monoid \<Rightarrow> 'a\<close>) $ S;
val carrier = Const (\<^const_name>\<open>monoid.carrier\<close>, \<^typ>\<open>'a monoid \<Rightarrow> 'a set\<close>) $ S;

val _ = prints ctxt "x * y" (mult $ x $ y);
val _ = prints ctxt "x * \<one> * y" (mult $ (mult $ x $ one) $ y);
val _ = prints ctxt "x \<in> carrier" (HOLogic.mk_mem (x, carrier));
(*the original constant at a type that the block's operation does not have*)
val _ = check "times at nat"
  (print ctxt (Const (\<^const_name>\<open>times\<close>, \<^typ>\<open>nat \<Rightarrow> nat \<Rightarrow> nat\<close>) $ Free ("m", \<^typ>\<open>nat\<close>) $ Free ("n", \<^typ>\<open>nat\<close>))
    = "m * n");
(*fewer arguments: the section*)
(*symbols before names (6.4 "打印" step 2); read back with its type, as G1 asks*)
val _ = check "the section" (print ctxt mult = "(*)");
val _ = check "the section reads back"
  (Syntax.read_term ctxt "(*) :: 'a \<Rightarrow> 'a \<Rightarrow> 'a" aconv mult);
val _ = check "the section applied" (print ctxt (mult $ x) = "(*) x");
(*a bound variable of the name: the name is not printed bare*)
val _ = check "a bound variable named like a name"
  (print ctxt (HOLogic.all_const \<^typ>\<open>'a set\<close> $
      Abs ("carrier", \<^typ>\<open>'a set\<close>, HOLogic.mk_mem (x, carrier)))
    <> "\<forall>carrier. x \<in> carrier");
\<close>

end

ML \<open>
(*at the top of the theory no structure is in scope: the operation of a structure is not
  folded without one*)
val ctxt = \<^context>;
val M = Free ("M", \<^typ>\<open>'a monoid\<close>);
(*no structure in scope: the structure is written (6.4 "打印" step 3)*)
val mult_M = Const (\<^const_name>\<open>monoid.mult\<close>, \<^typ>\<open>'a monoid \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $ M $
  Free ("x", \<^typ>\<open>'a\<close>) $ Free ("y", \<^typ>\<open>'a\<close>);
val _ = prints ctxt "x *\<^bsub>M\<^esub> y" mult_M;
\<close>

text \<open>Several keys for one operation (6.4 "打印" step 2; 6.8 P2 "一张表之内的先后"): the key whose
  entry comes first in the table of the source: the concept's own entries by build position from
  the largest, then those from its major parent.  The parent's name sorts before the child's, so
  the order of the rows of the printing table does not give this.\<close>

concept 'a pa = pop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes pa_triv: "True"
concept 'a pz = "'a pa" + pinv :: "'a \<Rightarrow> 'a" + assumes pz_triv: "True"

context pa
begin

notation pop (infixl \<open>\<odot>\<close> 70)
notation pop (infixl \<open>\<circledcirc>\<close> 70)

ML \<open>
val ctxt = \<^context>;
val pop = Const (\<^const_name>\<open>pa.pop\<close>, \<^typ>\<open>'a pa \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $ Free ("\<S>", \<^typ>\<open>'a pa\<close>);
(*two notations of the concept's own on one operation: the later one*)
val _ = prints ctxt "x \<circledcirc> y" (pop $ Free ("x", \<^typ>\<open>'a\<close>) $ Free ("y", \<^typ>\<open>'a\<close>));
\<close>

end

context pz
begin

notation pop (infixl \<open>\<cdot>\<close> 70)

ML \<open>
val ctxt = \<^context>;
val pop =
  Const (\<^const_name>\<open>pa.pop\<close>, \<^typ>\<open>'a pa \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $
    (Const (\<^const_name>\<open>pz.pa\<close>, \<^typ>\<open>'a pz \<Rightarrow> 'a pa\<close>) $ Free ("\<S>", \<^typ>\<open>'a pz\<close>));
(*the concept's own entry before those from its major parent*)
val _ = prints ctxt "x \<cdot> y" (pop $ Free ("x", \<^typ>\<open>'a\<close>) $ Free ("y", \<^typ>\<open>'a\<close>));
\<close>

notation pinv (\<open>_\<dagger>\<close> [1000] 999)

ML \<open>
val ctxt = \<^context>;
val pinv = Const (\<^const_name>\<open>pz.pinv\<close>, \<^typ>\<open>'a pz \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $ Free ("\<S>", \<^typ>\<open>'a pz\<close>);
(*a template that is no infix, its operand taken by the printer's eta-contraction: a bound
  variable of _abs again (P1.3)*)
val _ =
  prints ctxt "map (\<lambda>x. x\<dagger>) xs"
    (Const (\<^const_name>\<open>map\<close>, \<^typ>\<open>('a \<Rightarrow> 'a) \<Rightarrow> 'a list \<Rightarrow> 'a list\<close>) $
      Abs ("x", \<^typ>\<open>'a\<close>, pinv $ Bound 0) $ Free ("xs", \<^typ>\<open>'a list\<close>));
\<close>

end

ML \<open>
(*the same with a structure named x: the bound variable is named apart from it*)
val ([_], ctxt) = Proof_Context.add_fixes [(\<^binding>\<open>x\<close>, SOME \<^typ>\<open>'a pz\<close>, NoSyn)] \<^context>;
val t =
  Const (\<^const_name>\<open>map\<close>, \<^typ>\<open>('a \<Rightarrow> 'a) \<Rightarrow> 'a list \<Rightarrow> 'a list\<close>) $
    Abs ("y", \<^typ>\<open>'a\<close>,
      Const (\<^const_name>\<open>pz.pinv\<close>, \<^typ>\<open>'a pz \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $ Free ("x", \<^typ>\<open>'a pz\<close>) $ Bound 0) $
    Free ("xs", \<^typ>\<open>'a list\<close>);
val printed = print ctxt t;
val _ = check ("a structure named x, its operand taken by eta-contraction: " ^ quote printed ^ " reads back")
  (Syntax.read_term (Variable.declare_term t ctxt) printed aconv t);
\<close>

end
