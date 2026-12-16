(*The world of the tests of the rule at the put (block_deletion_plan.md 4.0 and 6; 25, 31.6 and
  32.7 of CONCEPT_DESIGN_B_REASONING.md), after the blocks of Late_Blocks, whose instance zq and
  whose checks of a level it uses.  The rules of the tests are stated here and declared by the
  tests themselves.  Late_Block_Put tests levels, Late_Trigger the theory, in theories that it
  makes below this one in both orders*)
theory Late_Put_World
  imports Late_Blocks
begin

text \<open>A completion stored alone of an entry of a rule of the two kinds
  (fable_deletion_order_followup.md 3 and 10).  Lt, filed under comm_monoid, gives cmt.  At the
  item row comm_group ?x \<Longrightarrow> comm_monoid (group.monoid ?x) it stores the item of cmt there, which
  the selector Simpset moves (tw to tz): cmt (group.monoid ?x) \<Longrightarrow> cmu (tz (group.monoid ?x)),
  with Lt as its only source.  The source equation group.monoid zq = zm of the instance zq
  completes it to G, gt below, stored alone.  The list of G holds the item of cmu on tz zm, which
  the selector Simpset moves (sw to sy), so that an activation of G stores it, without the
  premise of G (item_thm): cmu (tz zm) \<Longrightarrow> csg (sy (tz zm))\<close>

consts tw :: "'a monoid \<Rightarrow> 'a semigroup" tz :: "'a monoid \<Rightarrow> 'a semigroup"
  sw :: "'a semigroup \<Rightarrow> 'a semigroup" sy :: "'a semigroup \<Rightarrow> 'a semigroup"

concept 'a cmu = "'a semigroup" + assumes cu: "csg (sw \<S>)"
concept 'a cmt = "'a comm_monoid" + assumes ct: "cmu (tw \<S>)"

axiomatization where Lt: "comm_monoid M \<Longrightarrow> Q M \<Longrightarrow> cmt M"
  and twz: "tw M = tz M" and swy: "sw S = sy S"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms twz swy}))\<close>

lemma gt: "cmt zm \<Longrightarrow> cmu (tz zm)" sorry

text \<open>Completions of a closed entry: Ecg stores comm_monoid (un zm) at cg zq; the equation uz of
  Late_World completes it to comm_monoid zu, and vz that to comm_monoid zv.  The selector
  Simpset moves the item of semigroup on each, so that an activation of either stores it\<close>

axiomatization zsu :: "int semigroup" and zv :: "int monoid" and zsv :: "int semigroup"
  where vz: "zu = zv" and usu: "monoid.semigroup zu = zsu" and usv: "monoid.semigroup zv = zsv"
    and cmzu: "comm_monoid zu" and cmzv: "comm_monoid zv"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms usu usv}))\<close>

text \<open>An instance in comm_monoid: the fact monoid (comm_monoid.msub (un zm) Hm) is taken apart
  into comm_monoid (un zm)\<close>

concept_instance (in comm_monoid) msub: monoid
  where carrier = "H"
    mult = "semigroup.mult (monoid.semigroup \<S>)"
    one = "monoid.one \<S>"
  for H :: "'a set"
  sorry

axiomatization Hm :: "int set" where msub_zm: "monoid (comm_monoid.msub (un zm) Hm)"

text \<open>A forward-use rule (28), fu, whose product at monoid (pr (un zmp) znp) is
  comm_monoid (un zmp), which Ecg stores at cg zgp with semigroup zsp.  Handed over together in
  cj_pr, Ecg stores it in the activation of cg zgp and fu's product reaches it in a later round
  of the same traversal.  A second rule of the two kinds that stores what Ecg stores at cg zq:
  Ecg_int\<close>

consts pr :: "'a monoid \<Rightarrow> 'b monoid \<Rightarrow> ('a \<times> 'b) monoid"

axiomatization zgp :: "int group" and zmp :: "int monoid" and zsp :: "int semigroup"
  and znp :: "int monoid"
  where gmp: "group.monoid zgp = zmp" and usp: "monoid.semigroup (un zmp) = zsp"
    and fu: "monoid (pr M N) \<Longrightarrow> comm_monoid M"
    and cg_zgp: "cg zgp" and pr_zmp: "monoid (pr (un zmp) znp)"
    and cj_pr: "cg zgp \<and> monoid (pr (un zmp) znp)"
    and Ecg_int: "cg (G :: int group) \<Longrightarrow> cgu G"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms gmp usp}))\<close>

text \<open>A companion from strengthening (O section 9; code review ruling 4): kb is ka with one
  assumption more, and ki an instance of kb.  At comm_monoid zmk, Lk stores the item of kt there,
  which the selector Simpset moves onto ki (tw to tz, tz zmk to ki): kt zmk \<Longrightarrow> ka ki, in whose
  place strengthening puts its companion kt zmk \<Longrightarrow> kb ki, with Lk as its only source.  h_ki,
  handed over, gets the same companion in its place.  An activation of the companion stores the
  item of ka without a mark, kt zmk \<Longrightarrow> cmy zsk, under what was given; the supplementary
  activation of the companion gives only what ka does not, the item of kb (items on ki that a
  mark moves are passed over)\<close>

axiomatization zsk :: "int semigroup"

concept 'a ka = "'a semigroup" + assumes ka_c: "cmy zsk"
concept 'a kb = "'a ka" + assumes kb_c: "csg zsk"
concept 'a kt = "'a comm_monoid" + assumes kt_c: "ka (tw \<S>)"

concept_instance ki: kb where carrier = "UNIV :: int set"  mult = "(+)"
  sorry

axiomatization zmk :: "int monoid"
  where Lk: "comm_monoid M \<Longrightarrow> Q M \<Longrightarrow> kt M"
    and tzk: "tz zmk = ki" and cm_zmk: "comm_monoid zmk" and h_ki: "kt zmk \<Longrightarrow> ka ki"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms tzk}))\<close>

text \<open>For the again path through the rule at the put (code review ruling 1): fv, a forward-use
  rule (28) that acts only at comm_monoid (un ?M), so that a batch at comm_monoid (un zm) itself
  counts\<close>

axiomatization where fv: "comm_monoid (un M) \<Longrightarrow> monoid M"

text \<open>For the checks by the limit: a fact handed over in a conjunction with one whose instance
  term is taken apart, a counted step of the first stage after the entry of the first; it begins
  where the count, with what waits in the estimate, is below the limit (13.2)\<close>

axiomatization zg :: "int group" and Hg :: "int set"
  where cj_un: "comm_monoid (un zm) \<and> group (group.sub zg Hg)"
    and cj_zu: "comm_monoid zu \<and> group (group.sub zg Hg)"
    and cj_mixed: "cgu zq \<Longrightarrow> comm_monoid (un zm) \<and> group (group.sub zg Hg)"

ML \<open>
structure Put =
struct

structure R = Concept_Reasoner;

(*the theory that the attribute text, as "concept_intro del", gives on th*)
fun declared text th thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val toks =
      Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
    val src =
      Attrib.check_src ctxt (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
  in #2 (Thm.theory_attributes [Attrib.attribute_global thy src] (Thm.transfer thy th) thy) end;

(*th handed over to the theory*)
val extracted = declared "extract_concepts";

(*a theory below world of this name, made by the steps in their order*)
fun made world name steps =
  fold (fn step => step) steps (Theory.begin_theory (name, Position.none) [world]);

(*a check, in the output of out, that the theory last, named so, has the table of first*)
fun check_alike out label (name, first) (name', last) =
  let val (a, b) = (Late.table first, Late.table last) in
    S1.pass out (a = b)
      [label, name' ^ " has the table of " ^ name,
       "only in " ^ name' ^ ": " ^ commas (subtract (op =) a b),
       "only in " ^ name ^ ": " ^ commas (subtract (op =) b a)]
  end;

(*whether the theory keeps, as work that the limit has stopped, the step that takes apart the
  instance term of group (group.sub zg Hg)*)
fun sub_refused thy =
  #pieces (R.stored_work thy) |> exists (fn {kind, key, ...} =>
    kind = 1 andalso Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>group.sub\<close>) key);

(*the least limit up to 40 at which th, handed over to the theory, has that instance term taken
  apart*)
fun least_limit thy th =
  find_first (fn n =>
      not (sub_refused (extracted th (Config.put_global R.extraction_limit n thy))))
    (0 upto 40);

end
\<close>

end
