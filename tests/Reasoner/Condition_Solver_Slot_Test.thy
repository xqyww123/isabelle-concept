(*Simp uses a relation declared in the header of a concept, whose reflexivity and transitivity
  have the concept fact as condition (6.1 of CONCEPT_DESIGN_B_REASONING.md), on a structure
  variable whose concept fact is assumed, on a structure that only concept_fact knows, and in
  the block of the concept; the relation needs its own congruence rule as well.  Each check is an
  assertion; what is checked goes to condition_solver_slot_test.out next to this theory*)
theory Condition_Solver_Slot_Test
  imports Concept.Concept
begin

ML \<open>
structure CS =
struct

val out = \<^master_dir> + \<^path>\<open>condition_solver_slot_test.out\<close>;
val _ = File.write out "";

(*simp proves the proposition*)
fun proves ctxt s =
  can (Goal.prove ctxt [] [] (Syntax.read_prop ctxt s))
    (fn {context, ...} => HEADGOAL (asm_full_simp_tac context));

fun check label ctxt s expected =
  let
    val proved = proves ctxt s;
    fun word b = if b then "proved" else "not proved";
    val line = label ^ ": " ^ s ^ ": " ^ word proved;
  in
    File.append out (line ^ "\n");
    if proved = expected then ()
    else error ("condition solver slot test, " ^ line ^ ", expected " ^ word expected)
  end;

end
\<close>

concept 'a cs = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool" + f :: "'a \<Rightarrow> 'a"
  + assumes ax_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z"
    and ax_refl [cong "rx"]: "rx x x" and ax_sym: "rx x y \<Longrightarrow> rx y x"
    and ax_f [cong "rx"]: "rx x y \<Longrightarrow> rx (f x) (f y)"

text \<open>a structure that only concept_fact knows to be one\<close>
axiomatization idd :: "nat cs" where idd_cs [concept_intro]: "cs idd"

text \<open>an instance whose relation has a value\<close>
concept_instance csn: cs where carrier = "UNIV :: nat set" (transparent)  rx = "\<lambda>x y. even x = even y" (transparent)
  f = "\<lambda>x. x + 2" (transparent)
  by auto

ML \<open>
val variable = "cs (G :: 'a cs) \<Longrightarrow> cs.rx G a b \<Longrightarrow> cs.rx G (cs.f G a) (cs.f G b)";
val known = "cs.rx idd a b \<Longrightarrow> cs.rx idd (cs.f idd a) (cs.f idd b)";
val valued = "cs.rx csn a b \<Longrightarrow> cs.rx csn (cs.f csn a) (cs.f csn b)";
\<close>

text \<open>Before the relation has its own congruence rule, the sides of cs.rx G l r are not
  rewritten at cs.rx G\<close>

ML \<open>
CS.check "no own congruence rule" \<^context> variable false;
CS.check "no own congruence rule" \<^context> known false;
\<close>

lemma rx_cong [cong "cs.rx ?G"]:
  "cs G \<Longrightarrow> G = G' \<Longrightarrow> cs.rx G x x' \<Longrightarrow> cs.rx G y y' \<Longrightarrow> cs.rx G x y = cs.rx G' x' y'"
  by (metis cs.ax_sym cs.ax_trans)

text \<open>With it, simp proves the three goals.  The conditions cs G and cs idd of reflexivity and
  transitivity are proved as every condition is: cs G is assumed, cs idd is proved by
  concept_fact.  At the instance csn rx has a value\<close>

ML \<open>
CS.check "own congruence rule" \<^context> variable true;
CS.check "own congruence rule" \<^context> known true;
CS.check "own congruence rule" \<^context> valued true;
\<close>

context cs
begin
ML \<open>
CS.check "the block" \<^context> "rx a b \<Longrightarrow> rx (f a) (f b)" true;
\<close>
end

end
