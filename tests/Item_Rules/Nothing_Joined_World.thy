(*The world of the tests of what is taken out of a theorem and when (13.3, 22, 28, 30, 31 and
  32.4 of CONCEPT_DESIGN_B_REASONING.md): concepts with items that the selector Simpset moves,
  rules about them, among them one about an arbitrary structure, an entailment and a forward-use
  rule, none declared here; and the checks of what a step adds to the table of a theory*)
theory Nothing_Joined_World
  imports S4_World
begin

consts pk :: "'a group \<Rightarrow> 'b"  K0 :: "int group"  f3 :: "nat \<Rightarrow> 'a group \<Rightarrow> 'a group"
  Qt :: "'a \<Rightarrow> bool"

concept 'a twin = a :: "'a group" + b :: "'a group"
  + assumes ta: "comm_group a" and tb: "comm_group b"
concept 'a nest = p: "'a twin"
concept 'a rich = "'a twin" + assumes r: "twin (pk (twin.a \<S>) :: 'a twin)"
concept 'a konst = "'a twin" + assumes k: "comm_group K0"

concept_instance pair: twin
  where a = G (transparent)  b = K (transparent)
  if G: "comm_group G" and K: "comm_group K"
  for G :: "'a group" and K :: "'a group"
  sorry

text \<open>mz and mr are of a number, nw and rw of a group.  The items of nest and of rich on them are
  twin (pair .. ..), which the selector Simpset gives\<close>

consts Fa :: "nat \<Rightarrow> int group"  Fb :: "nat \<Rightarrow> int group"
  Ga :: "int group \<Rightarrow> int group"  Gb :: "int group \<Rightarrow> int group"
  zG :: "int group"  k0 :: nat  mz :: "nat \<Rightarrow> int nest"  mr :: "nat \<Rightarrow> int twin"
  nw :: "int group \<Rightarrow> int nest"  rw :: "int group \<Rightarrow> int twin"

axiomatization
  where mz_p: "nest.p (mz n) = pair (Fa n) (Fb n)"
    and mr_a: "pk (twin.a (mr n)) = pair (Fa n) (Fb n)"
    and nw_p: "nest.p (nw G) = pair (Ga G) (Gb G)"
    and rw_a: "pk (twin.a (rw G)) = pair (Ga G) (Gb G)"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms mz_p mr_a nw_p rw_a}))\<close>

lemma nest_mz0: "nest (mz k0)" sorry
lemma nest_mz: "0 < n \<Longrightarrow> nest (mz n)" sorry
lemma nest_nw: "group G \<Longrightarrow> nest (nw G)" sorry
lemma twin_mr: "0 < n \<Longrightarrow> twin (mr n)" sorry
lemma twin_rw: "group G \<Longrightarrow> twin (rw G)" sorry

text \<open>richI is a rule about an arbitrary structure, konstI an entailment, fw a forward-use rule\<close>

lemma richI: "twin T \<Longrightarrow> Qt T \<Longrightarrow> rich T" sorry
lemma konstI: "twin T \<Longrightarrow> konst T" sorry
lemma fw: "twin (pair G K) \<Longrightarrow> comm_group (f3 0 G)" sorry

ML \<open>
structure NJ =
struct

structure R = Concept_Reasoner;

(*steps of a theory, on the facts of these names*)
fun declared text name thy = S1.declared text (Global_Theory.get_thm thy name) thy;
val intro = declared "concept_intro";
val extraction = declared "concept_extraction";
val handed = declared "extract_concepts";
val delete = declared "concept_intro del";
(*the equation of this name, declared as a rewrite of an instance*)
fun equation name thy = S1.feed (R.Instance name) [Global_Theory.get_thm thy name] thy;

(*the entries that thy' has and thy has not*)
fun added thy thy' =
  subtract (op aconv) (R.theory_propositions thy) (R.theory_propositions thy');

(*a check, in the output of out, that thy' has these entries and no others beyond those of thy, up
  to the names of their variables*)
fun check_added out label thy thy' expected =
  let
    val ctxt = Proof_Context.init_global thy';
    val got = added thy thy';
    val want = map (Logic.varify_global o S1.prop ctxt) expected;
    val same = Pattern.equiv thy';
    fun list ps = commas (map (S1.show ctxt) ps);
  in
    S1.pass out (eq_set same (got, want))
      [label, string_of_int (length got) ^ " entries",
       "only there: " ^ list (subtract same want got),
       "only expected: " ^ list (subtract (same o swap) got want)]
  end;

(*the same of a step*)
fun check_step out label step thy expected =
  let val thy' = step thy in check_added out label thy thy' expected; thy' end;

end
\<close>

end
