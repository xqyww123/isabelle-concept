(*The concepts, the instances and the rules of the tests of the table of values
  (Concept_Type.values_headed_by) and of what a goal speaks of (Concept_Match), with what the
  checks use.  Every proof is sorry: nothing here is about proofs*)
theory Match_Base
  imports Concept.Concept
begin

section \<open>Concepts\<close>

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
    and one_in: "one \<in> carrier"
    and l_one: "x \<in> carrier \<Longrightarrow> mult one x = x"

concept 'a comm_monoid = "'a monoid" + assumes comm: "mult x y = mult y x"

concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
  + assumes l_inv: "x \<in> carrier \<Longrightarrow> mult (inv x) x = one"

concept 'a comm_group = "'a group" + assumes cm: "comm_monoid (group.monoid \<S>)"

concept 'a ring = "'a monoid" + plus :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + zero :: 'a + neg :: "'a \<Rightarrow> 'a"
  + add: "'a comm_group" where carrier = carrier  mult = plus  one = zero  inv = neg
  + assumes distrib: "mult x (plus y z) = plus (mult x y) (mult x z)"

text \<open>a value that the header computes; a component with components\<close>

concept 'a field = "'a ring" + recip :: "'a \<Rightarrow> 'a"
  + units: "'a group" where carrier = "carrier - {zero}"  mult = mult  one = one  inv = recip

concept ('a, 'b) pair_of = left: "'a ring" + right: "'b monoid"

text \<open>constants defined on a concept, and a relation to a structure\<close>

consts
  m_inv :: "'a group \<Rightarrow> 'a \<Rightarrow> 'a"
  pow :: "'a monoid \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a"
  dbl :: "'a monoid \<Rightarrow> 'a \<Rightarrow> 'a"
  subgroup :: "'a set \<Rightarrow> 'a group \<Rightarrow> bool"
  speaks :: "'a \<Rightarrow> bool"


section \<open>Instances\<close>

concept_family int

consts npow :: "nat \<Rightarrow> int \<Rightarrow> int"

concept_instance int: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = 0 (transparent)
  rewrites pow: "pow int.monoid n x = npow n x"  and dbl: "dbl int.monoid x = x + x"
  sorry

concept_instance int: comm_monoid sorry

concept_instance int: group
  where inv = uminus (transparent)
  rewrites m_inv: "m_inv int.group = uminus"
  sorry

concept_instance int: comm_group sorry

text \<open>a ring of its own; its component add has no source\<close>

concept_instance zr: ring
  where carrier = "UNIV :: int set" (transparent)  mult = "(*)" (transparent)  one = 1 (transparent)  plus = "(+)" (transparent)  zero = 0 (transparent)  neg = uminus (transparent)
  sorry

typedecl q
consts qa :: "q \<Rightarrow> q \<Rightarrow> q"  q0 :: q  qm :: "q \<Rightarrow> q \<Rightarrow> q"  q1 :: q  qn :: "q \<Rightarrow> q"  qr :: "q \<Rightarrow> q"
  qc :: "q set"

concept_instance qf: field
  where carrier = qc (transparent)  mult = qm (transparent)  one = q1 (transparent)  plus = qa (transparent)  zero = q0 (transparent)  neg = qn (transparent)  recip = qr (transparent)
  sorry

text \<open>with a parameter that both values fix; with a condition; parameters spread over two values\<close>

consts gp :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"  ge :: "nat \<Rightarrow> nat"  gc :: "nat set"
  cm :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"  cp :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"
  gt :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"
  fa :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool"  gb :: "nat \<Rightarrow> bool"

concept_instance par: "nat monoid"
  where carrier = gc (transparent)  mult = "gp k" (transparent)  one = "ge k" (transparent) for k :: nat
  sorry

concept_instance cnd: "nat monoid"
  where carrier = "{..<n}" (transparent)  mult = "cm n" (transparent)  one = 0 (transparent)
  rewrites pow: "pow (cnd n) = cp n"
  if pos: "0 < n" for n :: nat
  sorry

concept_instance two: "nat monoid"
  where carrier = gc (transparent)  mult = "gt a b" (transparent)  one = 0 (transparent) for a b :: nat
  sorry

concept_instance spread: "bool monoid"
  where carrier = UNIV (transparent)  mult = "fa a" (transparent)  one = "gb b" (transparent) for a b :: nat
  sorry

text \<open>with a type variable; with an equation of rewrites whose right side is no constant applied to
  the arguments of the left\<close>

concept_instance lst: "'a list monoid"
  where carrier = UNIV (transparent)  mult = "(@)" (transparent)  one = "[]" (transparent)
  sorry

consts st :: "int \<Rightarrow> int \<Rightarrow> int"

concept_instance scale: "int monoid"
  where carrier = UNIV (transparent)  mult = st (transparent)  one = 7 (transparent)
  rewrites pow: "pow scale n x = int n * x"
  sorry

text \<open>an instance in a concept, whose operations are those of the host\<close>

concept_instance (in group) sub: group
  where carrier = H (transparent)  mult = mult (transparent)  one = one (transparent)  inv = inv (transparent)
  if sub: "subgroup H \<S>" for H
  sorry

text \<open>values that the table leaves out, that begin with a pattern or are a parameter; one that is an
  abstraction, which it takes by its body\<close>

concept_instance prd: "(nat \<times> nat) monoid"
  where carrier = UNIV (transparent)  mult = "\<lambda>(a, b) (c, d). (a + c, b + d)" (transparent)  one = "(0, 0)" (transparent)
  sorry

concept_instance lam: "nat monoid"
  where carrier = UNIV (transparent)  mult = "\<lambda>x y. x + y + 1" (transparent)  one = e (transparent) for e :: nat
  sorry


section \<open>An equation of rewrites that never ends; a structure given as a whole\<close>

consts loop_at :: "'a monoid \<Rightarrow> nat"  next_at :: "nat \<Rightarrow> nat"

concept_instance looping: "nat monoid"
  where carrier = UNIV (transparent)  mult = "(*)" (transparent)  one = 1 (transparent)
  rewrites "loop_at looping = next_at (loop_at looping)"
  sorry


section \<open>Rules, none of them declared\<close>

context monoid
begin
lemma r_one: "mult (mult x one) one = x" sorry
lemma in_carrier: "x \<in> carrier \<Longrightarrow> H \<subseteq> carrier \<Longrightarrow> mult x one = x" sorry
lemma no_more: "finite H \<Longrightarrow> H \<subseteq> carrier" sorry
lemma bounded: "\<forall>x\<in>carrier. \<exists>y\<in>carrier. mult x y = mult y x" sorry
lemma at_one: "(\<And>x. x \<in> carrier \<Longrightarrow> P (mult x one)) \<Longrightarrow> P one" sorry
lemma in_or_out: "(mult x one = x \<Longrightarrow> P) \<Longrightarrow> (x \<notin> carrier \<Longrightarrow> Q \<Longrightarrow> P) \<Longrightarrow> P" sorry
lemma pow_one: "pow \<S> n one = one" sorry
lemma pow_mult: "pow \<S> (m * n) x = pow \<S> m (pow \<S> n x)" sorry
lemma dbl_eq: "dbl \<S> x = mult x x" sorry
lemma dbl_one: "dbl \<S> one = one" sorry
lemma loops: "loop_at \<S> = 0" sorry
end

lemma (in comm_monoid) l_comm: "mult x (mult y z) = mult y (mult x z)" sorry

context group
begin
lemma inv_inv: "x \<in> monoid.carrier (group.monoid \<S>) \<Longrightarrow> inv (inv x) = x" sorry
lemma m_inv_inv: "m_inv \<S> (m_inv \<S> x) = x" sorry
lemma finite_sub: "subgroup H \<S> \<Longrightarrow> finite H" sorry
lemma one_sub: "subgroup H \<S> \<Longrightarrow> monoid.one (group.monoid \<S>) \<in> H" sorry
lemma hom_two: "group K \<Longrightarrow> f (group.inv \<S> x) = group.inv K (f x)" sorry
end

lemma (in comm_group) swap: "mult (inv x) y = mult y (inv x)" sorry

lemma (in ring) plus_one: "plus (mult x one) zero = x" sorry


section \<open>What the checks use\<close>

ML \<open>
structure Test =
struct

(*texts with schematic variables as they are written*)
val schematic = Proof_Context.set_mode Proof_Context.mode_schematic;
val term = Syntax.read_term o schematic;
val prop = Syntax.read_prop o schematic;

(*terms as they are compared: up to the names of schematic variables and of type variables*)
val canonical =
  Term.map_types (Term.map_atyps (fn TFree (a, S) => TVar ((a, 0), S) | T => T))
  #> Envir.beta_eta_contract #> Concept_Reasoner.canonical;

fun check_terms ctxt name found expected =
  let
    val lines = cat_lines o map (fn (t, note) => "  " ^ Syntax.string_of_term ctxt t ^ note);
    fun same ((t, note), (t', note')) = canonical t aconv canonical t' andalso note = note';
  in
    if eq_list same (found, expected) then ()
    else error (name ^ ", found:\n" ^ lines found ^ "\nexpected:\n" ^ lines expected)
  end;

fun check name ok = if ok then () else error (name ^ ": WRONG");

(*the entries of the table of values for a constant, in their order: each the equation
  "field part xs = value", xs being the variables in place of the abstractions of the value,
  with ! where it comes from an instance, ? where its concept fact has a condition, and, where
  the user's simp does not read it, by and the facts x.f that lead there*)
fun check_values thy c expected =
  let
    val ctxt = Proof_Context.init_global thy;
    fun entry {value, bound, const, part, from_instance, conditions, unfolds, equations, ...} =
      (HOLogic.mk_eq (list_comb (const $ part, bound), value),
        (if from_instance then "!" else "") ^ (if conditions then "?" else "") ^
          (if unfolds then "" else " by " ^ commas equations));
  in
    check_terms ctxt ("the values that begin with " ^ c)
      (map entry (Concept_Type.values_headed_by thy c)) (map (apfst (term ctxt)) expected)
  end;

end
\<close>

end
