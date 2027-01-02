(*Goals that need what a theorem gives by the definitions and by forward-use rules, and where it is
  taken apart for them (13.3, 22, 28, 31 and 32.4 of CONCEPT_DESIGN_B_REASONING.md): at a fact of a
  proof, a premise of the goal and one of simp, also where the theory has the fact; at a place of
  import; at a theorem of the theory that is a fact, and at the completion of one.  A goal that
  needs a rule and then something taken out of its conclusion is not proved, and is after the have
  of the point between; so with a rule about an arbitrary structure whose first premise is a
  relation, where the relation is not itself a fact at hand*)
theory Nothing_Joined_Goals
  imports Nothing_Joined_World
begin

ML \<open>S1.start \<^theory>; open NJ\<close>

declare [[auto_concept_extraction]]

ML \<open>
(*the context of thy with these facts, given as text, handed over*)
fun with_facts facts thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val (ths, ctxt') =
      Assumption.add_assumes (map (Thm.cterm_of ctxt o S1.prop ctxt) facts) ctxt;
  in R.extract_concepts ths ctxt' end;
\<close>


section \<open>A fact that the theory has\<close>

text \<open>The theory has the fact as a theorem declared, or handed over, before or after the forward-use
  rule.  By itself it gives what the definitions take out of it, and not what the forward-use rule
  gives; as a fact of a proof, as a premise of the goal and as one of simp it gives both\<close>

lemma twin_pair0: "twin (pair (Fa k0) (Fb k0))" sorry

ML \<open>
  val base = \<^theory>;
  val item = "comm_group (Fa k0)" and product = "comm_group (f3 0 (Fa k0))";
  val forward = extraction "fw";
  val _ =
    [("nest_mz0", "nest (mz k0)"), ("twin_pair0", "twin (pair (Fa k0) (Fb k0))")]
    |> List.app (fn (name, fact) =>
      [("not in the theory", forward, false),
       ("declared", intro name #> forward, true),
       ("declared after the forward-use rule", forward #> intro name, true),
       ("handed over", handed name #> forward, true),
       ("handed over after the forward-use rule", forward #> handed name, true)]
      |> List.app (fn (place, steps, known) =>
        let
          val thy = steps base;
          val ctxt = Proof_Context.init_global thy;
          fun check what prove c expected =
            S1.verdict base (fact ^ " " ^ place ^ ", " ^ what ^ ": " ^ c) (prove c) expected;
          fun premise c = fact ^ " \<Longrightarrow> " ^ c;
        in
          check "no fact of the proof" (S1.proves ctxt) item known;
          check "no fact of the proof" (S1.proves ctxt) product false;
          [item, product] |> List.app (fn c =>
           (check "a fact of the proof" (S1.proves (with_facts [fact] thy)) c true;
            check "a premise of the goal" (S1.proves ctxt) (premise c) true;
            check "a premise of simp" (S1.simp_proves ctxt) (premise c) true))
        end));
\<close>

text \<open>The limit counts what the fact gives alike, whether the theory has it or not, and whether or
  not the limit has stopped the work on it there: the least limit at which nothing is left is one.
  Each of fp3 and fq3 gives both of fp2 and fq2 on the value of its component, and so on, so that
  what is below is reached by several ways.  The item of nest (mz k0) is moved into an instance,
  whose taking apart the limit 1 stops in the theory; so is that of nest (vnest.vn vz), which
  vnest vz gives by an item rule and does not store\<close>

concept 'a cc0 = bx :: "'a set"
concept 'a fp0 = "'a cc0" + assumes fp0: "Qt bx"
concept 'a fq0 = "'a cc0" + assumes fq0: "Qt bx"
concept 'a cc1 = ck1 :: "'a cc0"
concept 'a fp1 = "'a cc1" + assumes fp1_p: "fp0 ck1" and fp1_q: "fq0 ck1"
concept 'a fq1 = "'a cc1" + assumes fq1_p: "fp0 ck1" and fq1_q: "fq0 ck1"
concept 'a cc2 = ck2 :: "'a cc1"
concept 'a fp2 = "'a cc2" + assumes fp2_p: "fp1 ck2" and fp2_q: "fq1 ck2"
concept 'a fq2 = "'a cc2" + assumes fq2_p: "fp1 ck2" and fq2_q: "fq1 ck2"
concept 'a cc3 = ck3 :: "'a cc2"
concept 'a fp3 = "'a cc3" + assumes fp3_p: "fp2 ck3" and fp3_q: "fq2 ck3"
concept 'a fq3 = "'a cc3" + assumes fq3_p: "fp2 ck3" and fq3_q: "fq2 ck3"

consts cz0 :: "int cc0"  cz1 :: "int cc1"  cz2 :: "int cc2"  cz3 :: "int cc3"
axiomatization
  where cz1_eq: "ck1 cz1 = cz0"
    and cz2_eq: "ck2 cz2 = cz1"
    and cz3_eq: "ck3 cz3 = cz2"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms cz1_eq cz2_eq cz3_eq}))\<close>

lemma fp3_cz3: "fp3 cz3" sorry
lemma fp3_cz3_if: "Qt cz3 \<Longrightarrow> fp3 cz3" sorry
lemma fp0_fw: "fp0 S \<Longrightarrow> comm_group (f3 0 K0)" sorry

concept 'a vnest = vn :: "'a nest" + assumes nest_vn: "nest vn"
consts vz :: "int vnest"
axiomatization where vz_p: "nest.p (vnest.vn vz) = pair (Fa k0) (Fb k0)"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms vz_p}))\<close>

lemma nest_vz: "nest (vnest.vn vz)" sorry

ML \<open>
  val base = extraction "fp0_fw" \<^theory>;
  (*the least limit up to 200 at which the fact handed over leaves no work*)
  fun least_limit fact thy =
    (0 upto 200) |> find_first (fn n =>
      let
        val ctxt =
          Config.put_global R.extraction_limit n thy |> with_facts [fact];
        val {capped, stopped} = R.destruction_state ctxt;
      in null capped andalso null stopped end);
  (*a theorem that the theory has, and the fact handed over in the proof*)
  val _ =
    [("fp3_cz3", "fp3 cz3"), ("fp3_cz3_if", "Qt cz3 \<Longrightarrow> fp3 cz3"), ("nest_mz0", "nest (mz k0)"),
     ("nest_vz", "vnest vz")] |> List.app (fn (name, fact) =>
      let
        val without = least_limit fact base;
        fun print NONE = "none" | print (SOME n) = string_of_int n;
      in
        [("declared", intro name base), ("handed over", handed name base),
         ("handed over at the limit 1", handed name (Config.put_global R.extraction_limit 1 base))]
        |> List.app (fn (place, thy) =>
          let val n = least_limit fact thy in
            S1.pass \<^theory> (is_some n andalso n <> SOME 0 andalso n = without)
              [fact ^ ", " ^ name ^ " " ^ place, "the least limit " ^ print n,
               "without " ^ print without]
          end)
      end);
\<close>


section \<open>A rule and then what is taken out of its conclusion\<close>

declare nest_nw [concept_intro] and twin_rw [concept_intro] and richI [concept_intro]
  and konstI [concept_intro] and fw [concept_extraction]

text \<open>By itself such a goal is not proved.  The point between is, and with it in hand the goal\<close>

ML \<open>
  fun expect thy label facts goal =
    S1.expect (with_facts facts thy) (label ^ ": " ^ goal ^ ", from " ^ commas facts) goal;
  fun check_point thy label facts point goals =
   (expect thy label facts point true;
    goals |> List.app (fn c =>
     (expect thy label facts c false; expect thy label (facts @ [point]) c true)));
  val _ =
    check_point \<^theory> "a rule, its items" ["group zG"] "nest (nw zG)"
      ["twin (pair (Ga zG) (Gb zG))", "comm_group (Ga zG)"];
  val _ =
    check_point \<^theory> "a rule, then the forward-use rule" ["group zG"] "nest (nw zG)"
      ["comm_group (f3 0 (Ga zG))"];
  val _ =
    check_point \<^theory> "a rule about an arbitrary structure" ["group zG", "Qt (rw zG)"] "rich (rw zG)"
      ["comm_group (Ga zG)"];
  val _ =
    check_point \<^theory> "the same at a fact" ["twin (mr 2)", "Qt (mr 2)"] "rich (mr 2)"
      ["comm_group (Fa 2)"];
  val _ = check_point \<^theory> "an entailment" ["twin (mr 2)"] "konst (mr 2)" ["comm_group K0"];
\<close>

text \<open>Declared in a block, a statement or a proof, such a theorem is handed over\<close>

context notes [concept_intro] = nest_nw
begin

lemma
  assumes [concept_intro]: "group zG \<Longrightarrow> nest (mz 2)"
  shows True
proof -
  have [concept_intro]: "group zG \<Longrightarrow> nest (mz 3)" sorry
  ML_val \<open>
    val _ =
      [("a block", "Ga zG"), ("a statement", "Fa 2"), ("a proof", "Fa 3")]
      |> List.app (fn (place, G) =>
        S1.expect \<^context> ("declared in " ^ place) ("group zG \<Longrightarrow> comm_group (" ^ G ^ ")") true)
  \<close>
  show ?thesis ..
qed

end


section \<open>A rule whose first premise is a relation\<close>

text \<open>It is a backward rule with the relation as a condition, whose first argument only a fact at
  hand gives.  Not proved where the relation has a premise, where only a theorem of the theory
  gives it, and where an extraction rule makes it from a premise of the goal or of simp;
  proved where the relation is at hand\<close>

consts Rr :: "nat \<Rightarrow> int twin \<Rightarrow> bool"  Ry :: "nat \<Rightarrow> int twin \<Rightarrow> bool"

lemma rich_Rr: "Rr n T \<Longrightarrow> comm_group (twin.b T) \<Longrightarrow> rich T" sorry
lemma Rr_Ry: "Ry n T \<Longrightarrow> Rr n T" sorry
lemma Rr_mr: "Qt n \<Longrightarrow> Rr 0 (mr n)" sorry

declare rich_Rr [concept_intro] and Rr_Ry [concept_extraction] and Rr_mr [extract_concepts]

ML \<open>
  val thy = \<^theory>;
  val check = expect thy "a relation first";
  val host = "comm_group (twin.b (mr 3))" and goal = "rich (mr 3)" and relation = "Rr 0 (mr 3)";
  val _ = check [host, relation] goal true;
  val _ =
    [["Qt zG \<Longrightarrow> Rr 0 (mr 3)", "Qt zG"], ["Qt (3 :: nat)"]] |> List.app (fn facts =>
     (check (host :: facts) goal false; check (host :: facts @ [relation]) goal true));
  fun by prove what premises expected =
    S1.verdict thy ("a relation first, " ^ what ^ ": " ^ commas premises)
      (prove (Proof_Context.init_global thy) (space_implode " \<Longrightarrow> " (premises @ [goal])))
      expected;
  val _ =
    [(S1.proves, "premises of the goal"), (S1.simp_proves, "premises of simp")]
    |> List.app (fn (prove, what) =>
     (by prove what ["Ry 0 (mr 3)", host] false; by prove what [relation, host] true));
\<close>


section \<open>What is taken out of a completion\<close>

text \<open>The rules that the package makes at a concept are taken apart where an equation completes
  them, so an item of a structure is reached that only the equation tells: of hv by the view rule
  of nest, of rv by the item rule of rich; and an item of the own theorem of wi gets its form.
  The rule of an instance, here of ua, is stored alone, and so is its completion\<close>

consts mk :: "nat \<Rightarrow> int group \<Rightarrow> int group"  hv :: "int group \<Rightarrow> int nest"
  rv :: "int group \<Rightarrow> int twin"  dv :: "int group \<Rightarrow> int twin"  hn :: "int group \<Rightarrow> int nest"

concept 'a wnest = w: "'a nest" + assumes wr: "twin (pk (twin.a (nest.p w)) :: 'a twin)"

concept_instance ua: twin
  where a = "twin.a T" (transparent)  b = "twin.b T" (transparent)
  if T: "twin T"
  for T :: "'a twin"
  sorry
concept_instance wi: wnest
  where w = "hn G" (transparent)
  rewrites wi_p: "nest.p (hn G) = pair (mk 1 G) (mk 2 G)"
  if Q: "Qt G" and N: "nest (hn G)"
  for G :: "int group"
  sorry

lemma nest_hn [concept_intro]: "group G \<Longrightarrow> nest (hn G)" sorry
lemma nest_hv [concept_intro]: "group G \<Longrightarrow> nest (hv G)" sorry
lemma rich_rv [concept_intro]: "group G \<Longrightarrow> rich (rv G)" sorry
lemma twin_dv [concept_intro]: "group G \<Longrightarrow> twin (dv G)" sorry
lemma hv_eq: "concept (hv G) \<Longrightarrow> nest.p (hv G) = pair (mk 3 G) (mk 4 G)" sorry
lemma rv_eq: "concept (rv G) \<Longrightarrow> pk (twin.a (rv G)) = pair (mk 5 G) (mk 6 G)" sorry
lemma ua_eq: "concept (dv G) \<Longrightarrow> ua (dv G) = pair (mk 7 G) (mk 8 G)" sorry

setup \<open>["hv_eq", "rv_eq", "ua_eq"] |> fold (fn name => fn thy =>
  Context.theory_map
    (R.add_instance_equations
      {declaration = R.Instance name, conditioned = true,
       rewrites = [Global_Theory.get_thm thy name], pos = Position.none}) thy)\<close>

ML \<open>
  val check = expect \<^theory>;
  val _ = check "a view rule completed" ["group zG"] "comm_group (mk 3 zG)" true;
  val _ = check "an item rule completed" ["group zG"] "comm_group (mk 5 zG)" true;
  val _ =
    check "an item of the own theorem of an instance" ["group zG", "Qt zG"]
      "twin (pk (mk 1 zG) :: int twin)" true;
  val _ =
    check_point \<^theory> "the rule of an instance completed" ["group zG"]
      "twin (pair (mk 7 zG) (mk 8 zG))" ["comm_group (mk 7 zG)"];
\<close>


section \<open>What the own theorem of an instance gives\<close>

text \<open>A condition of an instance follows from a rule about it, and an item from its conditions in
  hand, also where one of them is under a quantifier\<close>

consts Q1 :: "int group \<Rightarrow> bool"  mm :: "int group \<Rightarrow> int group"  nz :: "nat set \<Rightarrow> bool"

lemma comm_group_mm [concept_intro]: "comm_group G \<Longrightarrow> comm_group (mm G)" sorry

concept_instance q1: twin
  where a = "mk 9 G" (transparent)  b = "mk 10 G" (transparent)
  if Q: "Q1 G" and A: "comm_group (mk 9 G)" and B: "comm_group (mk 10 G)"
  for G :: "int group"
  sorry
concept_instance p3: nest
  where p = "pair (mm (S 0)) (mm (S 0))" (transparent)
  if S: "\<And>i. i \<in> I \<Longrightarrow> comm_group (S i)" and I: "0 \<in> I" and nz: "nz I"
  for I :: "nat set" and S :: "nat \<Rightarrow> int group"
  sorry

lemma twin_q1 [concept_intro]: "group G \<Longrightarrow> twin (q1 G)" sorry

ML \<open>
  val check = expect \<^theory>;
  val _ = check "a condition of an instance, from a rule" ["group zG"] "comm_group (mk 9 zG)" true;
  val _ =
    S1.expect \<^context> "an item of an instance, from its conditions"
      "(\<And>i. i \<in> I \<Longrightarrow> comm_group (S i)) \<Longrightarrow> 0 \<in> I \<Longrightarrow> nz I \<Longrightarrow> comm_group (mm (S 0) :: int group)" true;
\<close>


section \<open>A place of import\<close>

text \<open>The fact at a place of import is taken apart in a context of its own, where the forward-use
  rule acts: a condition of the equation of cq is closed by it, at an instance declared after the
  rule and by of_concept in a proof, and the copy tells the value of its projection\<close>

concept 'a sq = scar :: "'a set"
concept 'a gq = "'a sq" + ginv :: "'a \<Rightarrow> 'a"

consts tags :: "'a sq \<Rightarrow> bool"

concept_instance zq: sq
  where scar = "{monoid.one (group.monoid G)}" (transparent)
  for G :: "'a group"
  sorry
concept_instance cq: gq
  where sq = "zq G" (transparent)  ginv = "group.inv G" (transparent)
  if c: "comm_group (f3 0 G)"
  for G :: "'a group"
  sorry

lemma (in twin) tags_twin: "tags (gq.sq (cq (twin.a \<S>)))" sorry
lemma (in nest) tags_nest [concept_export]: "tags (gq.sq (cq (twin.a (nest.p \<S>))))" sorry

concept_instance tm: nest
  where p = "pair (mk 11 G) (mk 12 G)" (transparent)
  if c: "twin (pair (mk 11 G) (mk 12 G))"
  for G :: "int group"
  sorry

ML \<open>
  (*a check that the conclusion of th is the proposition given as text*)
  fun check_copy ctxt label th s =
    let val c = Thm.concl_of th in
      S1.pass \<^theory> (Pattern.equiv \<^theory> (c, Logic.varify_types_global (S1.prop ctxt s)))
        [label, S1.show ctxt c, "expected " ^ s]
    end;
  val _ =
    check_copy \<^context> "the copy at an instance" @{thm tm.tags_nest} "tags (zq (mk 11 ?G))";
\<close>

lemma
  fixes G K :: "int group"
  assumes "twin (pair G K)"
  shows True
proof -
  ML_val \<open>
    check_copy \<^context> "of_concept in a proof" @{thm twin.tags_twin [of_concept "twin (pair G K)"]}
      "tags (zq G)"
  \<close>
  show ?thesis ..
qed

ML \<open>S1.finish \<^theory>\<close>

end
