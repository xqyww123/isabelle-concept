(*A premise of a rule is brought into its form where the premises before it are held, as the
  conclusion is under all of them.  w_v rewrites rw x under concept (rp x), and s_v rewrites sw x
  under concept (rv x), the form of concept (rw x) there.  A premise does not see one that comes
  later, nor the premises of another premise; a premise that is no concept fact is held, and
  stays as it is written.  Last, the goals that are told where no premise gives the condition of
  the equation that meets each of them, also where the selector Simpset moves the items of the
  fact*)
theory G9_Premises
  imports G_World
begin

ML \<open>G.start \<^theory>\<close>

axiomatization rp rw rv sw sv tw tv ow ov ra rb rc rd re rf :: "nat \<Rightarrow> int monoid"
  and Pq :: "int monoid \<Rightarrow> bool" and kp kw kv :: "nat \<Rightarrow> nat \<Rightarrow> int monoid"
  where w_v: "concept (rp x) \<Longrightarrow> rw x = rv x"
    and s_v: "concept (rv x) \<Longrightarrow> sw x = sv x"
    and t_v: "concept (tw x) \<Longrightarrow> tw x = tv x"
    and o_v: "concept (tv x) \<Longrightarrow> ow x = ov x"
    and k_v: "concept (kp i x) \<Longrightarrow> kw i x = kv i x"
    and after: "concept (rp x) \<Longrightarrow> concept (rw x) \<Longrightarrow> concept (ra x)"
    and before: "concept (rw x) \<Longrightarrow> concept (rp x) \<Longrightarrow> concept (rb x)"
    and chain: "concept (rp x) \<Longrightarrow> concept (rw x) \<Longrightarrow> concept (sw x) \<Longrightarrow> concept (rc x)"
    and other: "concept (rp x) \<Longrightarrow> Pq (rw x) \<Longrightarrow> concept (rw x) \<Longrightarrow> concept (rd x)"
    and inner: "(Pq (rp x) \<Longrightarrow> concept (rp x)) \<Longrightarrow> concept (rw x) \<Longrightarrow> concept (re x)"
    and itself: "concept (tw x) \<Longrightarrow> concept (ow x) \<Longrightarrow> concept (rf x)"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms w_v s_v t_v o_v k_v}))\<close>
declare after [concept_intro] before [concept_intro] chain [concept_intro] other [concept_intro]
  inner [concept_intro] itself [concept_intro]

ML \<open>
  fun stored goal expected = G.expect \<^theory> (G.entries \<^context> [goal]) expected;
  val _ = stored "concept (ra a)"
    "\<lbrakk>concept (rp ?x); concept (rv ?x)\<rbrakk> \<Longrightarrow> concept (ra ?x)";
  (*the premise that the later one could simplify*)
  val _ = stored "concept (rb a)"
    "\<lbrakk>concept (rw ?x); concept (rp ?x)\<rbrakk> \<Longrightarrow> concept (rb ?x)";
  val _ = stored "concept (rc a)"
    "\<lbrakk>concept (rp ?x); concept (rv ?x); concept (sv ?x)\<rbrakk> \<Longrightarrow> concept (rc ?x)";
  val _ = stored "concept (rd a)"
    "\<lbrakk>concept (rp ?x); Pq (rw ?x); concept (rv ?x)\<rbrakk> \<Longrightarrow> concept (rd ?x)";
  val _ = stored "concept (re a)"
    "\<lbrakk>Pq (rp ?x) \<Longrightarrow> concept (rp ?x); concept (rw ?x)\<rbrakk> \<Longrightarrow> concept (re ?x)";
  (*a premise that gives the condition of an equation on its own structure is held in its simpler
    writing, which o_v asks for, and stays as it is written*)
  val _ = stored "concept (rf a)"
    "\<lbrakk>concept (tw ?x); concept (ov ?x)\<rbrakk> \<Longrightarrow> concept (rf ?x)";
\<close>

concept 'a many = m1 :: "'a monoid" + m2 :: "'a monoid" + m3 :: "'a monoid" + m4 :: "'a monoid"
  + assumes w1: "monoid m1" and w2: "monoid m2" and w3: "monoid m3" and w4: "monoid m4"

axiomatization mm :: "nat \<Rightarrow> int many" and mi :: "nat \<Rightarrow> nat \<Rightarrow> int monoid"
  where m1_mm: "many.m1 (mm x) = mi 1 x" and m2_mm: "many.m2 (mm x) = mi 2 x"
    and m3_mm: "many.m3 (mm x) = mi 3 x" and m4_mm: "many.m4 (mm x) = mi 4 x"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms m1_mm m2_mm m3_mm m4_mm}))\<close>

ML \<open>
  (*each premise is put into the context once: the goals grow with the number of premises, and not
    with the items*)
  fun told fact item n =
    let
      val goals = Unsynchronized.ref 0;
      val ctxt = Concept_Search.count_goals_for_tests goals (G.fixed [("x", "nat")] \<^context>);
      fun prem i = "concept (kw " ^ string_of_int i ^ " x) \<Longrightarrow> ";
      val ctxt' = G.handed ctxt [implode (map prem (1 upto n)) ^ fact];
      val _ = if G.entries ctxt' [item] = "" then error ("no entry for " ^ item) else ();
    in string_of_int n ^ " premises: " ^ string_of_int (! goals) end;
  fun check_told fact item =
    G.expect \<^theory> (commas (map (told fact item) [5, 10, 20]))
      "5 premises: 18, 10 premises: 38, 20 premises: 78";
  val _ = check_told "concept (ra x)" "concept (ra x)";
  val _ = check_told "many (mm x)" "monoid (mi 3 x)";
\<close>

end
