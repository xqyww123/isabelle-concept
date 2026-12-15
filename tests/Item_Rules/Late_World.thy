(*The world of the tests of the late pass (32.5 of CONCEPT_DESIGN_B_REASONING.md): an introduction
  rule about an arbitrary structure that comes after the entries it applies to walks them, so
  that the table is the same in every order of declarations.  The tests declare the instance and
  the rules themselves; they use the checks of S1_World.  Each test writes NAME.out beside its
  theory; a FAIL fails the build*)
theory Late_World
  imports S4_World
begin

consts un :: "'a monoid \<Rightarrow> 'a monoid"

concept 'a cgu = "'a group" + assumes u: "comm_monoid (un (group.monoid \<S>))"
concept 'a abel = "'a cgu" + assumes ab: "csg (monoid.semigroup (group.monoid \<S>))"
concept 'a cmy = "'a semigroup"
concept 'a cmx = "'a comm_monoid" + assumes cx: "cmy (monoid.semigroup \<S>)"

consts Pl :: "'a \<Rightarrow> bool"

text \<open>The rules of the tests: Lcg gives cgu on a cg; L2, filed under cgu, gives abel; L3, filed
  under comm_monoid, gives cmx.  On the instance zq, whose monoid is zm, Lcg stores
  comm_monoid (un zm), L2 at cgu zq stores csg (monoid.semigroup zm), and L3 at
  comm_monoid (un zm) stores cmy zs\<close>

axiomatization where
  Lcg: "cg G \<Longrightarrow> Pl G \<Longrightarrow> cgu G"
  and L2: "cgu G \<Longrightarrow> Qg G \<Longrightarrow> abel G"
  and L3: "comm_monoid M \<Longrightarrow> Q M \<Longrightarrow> cmx M"

text \<open>The selector Simpset moves the item of cmx on un zm, so that L3 stores it (31.1)\<close>

axiomatization zs :: "int semigroup" where us: "monoid.semigroup (un zm) = zs"
setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms us}))\<close>

text \<open>For reach through an ancestor: cmd, below comm_monoid, has no rule of its own; L3 at cmd zz
  stores cmy zs2, which the selector Simpset moves\<close>

concept 'a cmd = "'a comm_monoid"
axiomatization zz :: "int monoid" and zs2 :: "int semigroup"
  where uzz: "monoid.semigroup zz = zs2" and cmd_zz: "cmd zz"
setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms uzz}))\<close>

text \<open>For the deletions that put back: Lcg2 stores what Lcg stores; the equation uz, fed as the
  declaration of a concept, completes comm_monoid (un zm) to comm_monoid zu\<close>

axiomatization zu :: "int monoid" where
  Lcg2: "Pl G \<Longrightarrow> cg G \<Longrightarrow> cgu G"
  and uz: "un zm = zu"

text \<open>For the item rows: the tests declare a concept with an item on un2 (group.monoid ?S); the
  selector Simpset moves the item of cmx there, so that L3 stores it\<close>

consts un2 :: "'a monoid \<Rightarrow> 'a monoid" sm :: "'a monoid \<Rightarrow> 'a semigroup"
axiomatization where usm: "monoid.semigroup (un2 M) = sm M"
setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms usm}))\<close>

ML \<open>
structure Late =
struct

structure R = Concept_Reasoner;

(*the table of the theory: each entry, printed in the theory with its sources and its depth
  note, sorted; a declaration walked by its kind and the base name of its constant, so that the
  tables of two theories that declare zq each compare*)
fun table thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val declaration = space_implode " " o map Long_Name.base_name o space_explode " ";
    fun line p =
      let
        val sources =
          (case R.entry_sources thy p of
            SOME {rules, given, completions_of} =>
              "rules " ^ commas (sort_strings (map (S1.show ctxt) rules)) ^
              (if given then "; given" else "") ^
              "; completions of " ^ commas (sort_strings (map (S1.show ctxt) completions_of))
          | NONE => "no sources");
        val note =
          (case R.entry_note thy p of
            SOME (SOME {walked, ...}, through_body) =>
              "walked " ^ commas (map declaration walked) ^
              (if through_body then "; through a body" else "")
          | SOME (NONE, through_body) =>
              "own right" ^ (if through_body then "; through a body" else "")
          | NONE => "no note");
      in S1.show ctxt p ^ " | " ^ sources ^ " | " ^ note end;
  in sort_strings (map line (R.theory_propositions thy)) end;

(*whether the table has an entry with this conclusion, up to the names of its variables, and
  with this rule among its sources*)
fun has_from thy ctxt s rule =
  let val p = Logic.varify_types_global (S1.prop ctxt s) in
    R.theory_propositions thy |> exists (fn q =>
      Pattern.matches thy (p, Logic.strip_imp_concl q) andalso
      Pattern.matches thy (Logic.strip_imp_concl q, p) andalso
      (case R.entry_sources thy q of
        SOME {rules, ...} => member (op aconv) rules (R.rule_prop rule)
      | NONE => false))
  end;

(*the three witnesses on zq, each with the rule that stores it*)
fun witnesses ctxt =
  [("comm_monoid (un zm)", @{thm Lcg}),
   ("csg (monoid.semigroup zm)", @{thm L2}),
   ("cmy zs", @{thm L3})];

fun check_witnesses ctxt label =
  let val thy = Proof_Context.theory_of ctxt in
    witnesses ctxt |> List.app (fn (s, rule) =>
      S1.pass thy (has_from thy ctxt s rule)
        [label, s, "from " ^ Thm_Name.short (Thm.get_name_hint rule)])
  end;

(*the tables of these theories, each with its name: alike*)
fun check_tables thy label theories =
  let
    val tables = map (fn p => (Context.theory_base_name p, table p)) theories;
    val (name0, table0) = hd tables;
    val _ = S1.note thy ("  " ^ name0 ^ ": " ^ string_of_int (length table0) ^ " entries");
    val _ = List.app (S1.note thy o prefix "    ") table0;
  in
    tl tables |> List.app (fn (name, t) =>
      S1.pass thy (t = table0)
        [label, name ^ " has the table of " ^ name0,
         "only in " ^ name ^ ": " ^ commas (subtract (op =) table0 t),
         "only in " ^ name0 ^ ": " ^ commas (subtract (op =) t table0)])
  end;

(*the tables of the parents of the theory: alike*)
fun check_parents ctxt label =
  let val thy = Proof_Context.theory_of ctxt
  in check_tables thy label (Theory.parents_of thy) end;

(*the tables of the ancestors of the theory with these names: alike*)
fun check_named ctxt label names =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun ancestor name =
      the (find_first (fn a => Context.theory_base_name a = name) (Theory.ancestors_of thy));
  in check_tables thy label (map ancestor names) end;

end
\<close>

end
