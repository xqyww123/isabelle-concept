(*the premise states of the ready-made solver simplifier (concept_search.ML, premise_state_of):
  in one search, closings with and without a step bound of their own keep separate states
  for the number of hypotheses in force and the premises L.  Each condition is rewritten in
  the context left by simplifying L; the simplification ends as asm_full_simp_tac
  ends, on the subgoal L' ==> c'.  Each case states the outcome without premise states too; the
  cases that differ from it do so by design (the rules and procedures on an implication and
  those on the binders of the subgoal's parameters, fewer steps).  Every case is a search at an
  entrance: the hypotheses are premises in force (with_premises), the closing the simplifier
  within 400 steps unless the case says otherwise.  T1-T7 also check what asm_full_simp_tac
  makes of the subgoal itself.  What is checked is also written to premise_states_test.out*)
theory Premise_States_Test
  imports Search_Test
begin

concept 'a pz = pzv :: 'a

consts pY :: "'b \<Rightarrow> bool" pW :: "'b \<Rightarrow> bool"

axiomatization
  pz_top :: "nat \<Rightarrow> 'a pz" and pz_top0 :: "nat \<Rightarrow> 'a pz"
  and pz_sp :: "nat \<Rightarrow> 'a pz" and pz_nest :: "nat \<Rightarrow> 'a pz"
  and pz_two :: "nat \<Rightarrow> 'a pz" and pz_g :: "nat \<Rightarrow> 'a pz"
  and pz_one :: "nat \<Rightarrow> 'a pz" and pz_c4 :: "nat \<Rightarrow> 'a pz"
  and pz_c4b :: "nat \<Rightarrow> 'a pz" and pz_c2 :: "nat \<Rightarrow> 'a pz"
  and pz_h :: "nat \<Rightarrow> 'a pz" and pz_v :: "nat \<Rightarrow> 'a pz"
  and pz_b :: "nat \<Rightarrow> 'a pz" and pz_p :: "nat \<Rightarrow> 'a pz"
  and pz_r :: "(nat \<Rightarrow> bool) \<Rightarrow> 'a pz" and pz_fc :: "nat \<Rightarrow> 'a pz"
  and pz_fc2 :: "nat \<Rightarrow> 'a pz" and pz_fv :: "nat \<Rightarrow> 'a pz"
  and pz_fs :: "nat \<Rightarrow> 'a pz" and pz_k :: "nat \<Rightarrow> 'a pz"
  and pz_nc :: "nat \<Rightarrow> 'a pz" and pz_f :: "nat \<Rightarrow> 'a pz"
  and pz_sv :: "nat \<Rightarrow> 'a pz" and pz_sq :: "nat \<Rightarrow> 'a pz"
  and pz_sb :: "nat \<Rightarrow> 'a pz" and pz_sr :: "nat \<Rightarrow> 'a pz"
  and pz_w1m :: "nat \<Rightarrow> 'a pz" and pz_w2c :: "nat \<Rightarrow> 'a pz"
  and pz_wa :: "nat \<Rightarrow> 'a pz" and pz_wb :: "nat \<Rightarrow> 'a pz"
  and pz_wc :: "nat \<Rightarrow> 'a pz" and pz_wd :: "nat \<Rightarrow> 'a pz"
  and pz_we :: "nat \<Rightarrow> 'a pz" and pz_g2 :: "nat \<Rightarrow> nat \<Rightarrow> 'a pz"
  and pz_wf :: "nat \<Rightarrow> 'a pz" and pz_h0 :: "nat \<Rightarrow> 'a pz"
  and pz_w4a :: "nat \<Rightarrow> 'a pz" and pz_w4b :: "nat \<Rightarrow> 'a pz"
  and pz_fy :: "nat \<Rightarrow> nat \<Rightarrow> 'a pz" and pz_w5a :: "nat \<Rightarrow> 'a pz"
  and pz_fa :: "nat \<Rightarrow> 'a pz" and pz_w5b :: "nat \<Rightarrow> 'a pz"
  and pz_w5c :: "nat \<Rightarrow> 'a pz" and pz_fx :: "nat \<Rightarrow> 'a pz"
  and pz_w6 :: "nat \<Rightarrow> 'a pz" and pz_pr :: "nat \<times> nat \<Rightarrow> 'a pz"
  and pz_w7 :: "nat \<Rightarrow> 'a pz" and pz_f7 :: "nat \<Rightarrow> 'a pz"
  and pz_cv :: "nat \<Rightarrow> 'a pz" and pz_eqc :: "nat \<Rightarrow> 'a pz"
  and pz_vs :: "nat \<Rightarrow> 'a pz" and pz_gd :: "nat \<Rightarrow> 'a pz"
  and pz_e :: "nat \<Rightarrow> 'a pz" and pz_cj :: "nat \<Rightarrow> 'a pz"
  and pA :: "nat \<Rightarrow> bool" and pB :: "nat \<Rightarrow> bool" and pR :: "nat \<Rightarrow> bool"
  and pC :: "nat \<Rightarrow> bool" and pD :: "nat \<Rightarrow> bool" and pE :: "nat \<Rightarrow> bool"
  and pF :: "nat \<Rightarrow> bool" and pK :: "nat \<Rightarrow> bool" and pL :: "nat \<Rightarrow> bool"
  and pQ :: "nat \<Rightarrow> bool" and pM :: "nat \<Rightarrow> bool" and pS :: "nat \<Rightarrow> bool"
  and pT :: "nat \<Rightarrow> bool" and pG :: "nat \<Rightarrow> bool" and pN :: "nat \<Rightarrow> bool"
  and pP :: "nat \<Rightarrow> bool" and pQ2 :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  and pPy :: "nat \<Rightarrow> nat \<Rightarrow> bool" and pR2 :: "nat \<times> nat \<Rightarrow> bool"
  and pV :: "nat \<Rightarrow> nat \<Rightarrow> bool" and fz :: "nat \<Rightarrow> nat" and a0 :: nat
  and pJ :: "nat \<Rightarrow> bool" and pI :: "nat \<Rightarrow> bool"
where
  \<comment> \<open>two conditions under the same hypotheses, the second with the variables a, b that the
    rule leaves and a binder of their type\<close>
  pz_top_r:
    "pA (n + 0) \<Longrightarrow> (\<forall>z::nat. a + z = b + z \<longrightarrow> pB (n + 0)) \<Longrightarrow> pz (pz_top n)"
  and pz_top0_r: "pA (n + 0) \<Longrightarrow> pB (n + 0) \<Longrightarrow> pz (pz_top0 n)"
  \<comment> \<open>a hypothesis that the looper splits\<close>
  and pz_sp_r: "pR 1 \<or> pR 2 \<Longrightarrow> pz (pz_sp n)"
  \<comment> \<open>a condition that the final lookup closes with a hypothesis nested three deep\<close>
  and pz_nest_r: "(pC (n + 0) \<longrightarrow> pD n \<longrightarrow> pE n \<longrightarrow> pF n) \<Longrightarrow> pz (pz_nest n)"
  \<comment> \<open>two conditions under a hypothesis whose simplification starts a search\<close>
  and pz_two_r: "pL (n + 0) \<Longrightarrow> pL (0 + n) \<Longrightarrow> pz (pz_two n)"
  and pz_g_r: "pz (pz_g n)"
  and pK_eq: "pz (pz_g n) \<Longrightarrow> pK n = pL n"
  \<comment> \<open>a rule with an implication on its left side; a condition under many hypotheses\<close>
  and imp7: "(pA 7 \<Longrightarrow> PROP P) \<equiv> PROP P"
  and q7: "pA 7 \<Longrightarrow> pQ 7"
  and pz_one_r: "pQ (n + 0) \<Longrightarrow> pz (pz_one n)"
  and q3: "pQ 3" and p7: "pA 7"
  \<comment> \<open>C4: the premise pB n of a condition, and the same premise from a wrapper\<close>
  and pz_c4_r:
    "(pB n \<Longrightarrow> pC (n + 0)) \<Longrightarrow> (pB n \<Longrightarrow> pz (pz_c4b n)) \<Longrightarrow> pz (pz_c4 n)"
  and pz_c4b_r: "pC (n + 0) \<Longrightarrow> pz (pz_c4b n)"
  and pC_ab: "pA n \<Longrightarrow> pB n \<Longrightarrow> pC n"
  \<comment> \<open>C2: the subgoal of pM (n + 0) in two situations\<close>
  and pz_c2_r: "pL (n + 0) \<Longrightarrow> pM (n + 0) \<Longrightarrow> pz (pz_c2 n)"
  and pz_c2b_r: "pz (pz_h n) \<Longrightarrow> pz (pz_c2 n)"
  and pz_h_r: "pM (n + 0) \<Longrightarrow> pz (pz_h n)"
  \<comment> \<open>runs for values: a, R, U are left by the rules\<close>
  and pz_v_r: "pS (a + 0) \<Longrightarrow> pz (pz_v n)"
  and pz_b_r: "(R n \<Longrightarrow> pT n) \<Longrightarrow> pz (pz_r R) \<Longrightarrow> pz (pz_b n)"
  and pz_p_r: "U n \<Longrightarrow> pz (pz_r U) \<Longrightarrow> pz (pz_p n)"
  and pz_r_r: "pz (pz_r R)"
  and pT_true: "pT n" and pG_false: "\<not> pG n"
  \<comment> \<open>fits_closing: a parameter that does not occur (the counter); frozen variables of two
    types (a variable); frozen type variables of two sorts (a sort); frozen variables two,
    then one (they fit)\<close>
  and pz_fc_r: "(\<And>x :: nat. pB (n + 0)) \<Longrightarrow> pz (pz_fc2 n) \<Longrightarrow> pz (pz_fc n)"
  and pz_fc2_r: "pB (n + 0) \<Longrightarrow> pz (pz_fc2 n)"
  and pz_fv_r:
    "(\<forall>z :: nat. a + z = z \<longrightarrow> pB (n + 0)) \<Longrightarrow> (c \<longrightarrow> pB (n + 0)) \<Longrightarrow> pz (pz_fv n)"
  and pz_fs_r:
    "(pY (undefined :: 'c :: type) \<longrightarrow> pB (n + 0)) \<Longrightarrow>
      (pW (undefined :: 'd :: order) \<longrightarrow> pB (n + 0)) \<Longrightarrow> pz (pz_fs n)"
  and pz_k_r:
    "(\<forall>z :: nat. a + z = b + z \<longrightarrow> pB (n + 0)) \<Longrightarrow>
      (\<forall>z :: nat. a + z = 1 + z \<longrightarrow> pB (n + 0)) \<Longrightarrow> pz (pz_k n)"
  \<comment> \<open>a state without a context: a rule on an implication that takes the conclusion away\<close>
  and imp_nc: "(pN 9 \<Longrightarrow> PROP X) \<equiv> Trueprop True"
  and pz_nc_r: "pQ (n + 0) \<Longrightarrow> pQ (0 + n) \<Longrightarrow> pz (pz_nc n)"
  \<comment> \<open>T1-T7 of the decision on the rules at the binder of a parameter: a wrapper with the
    parameter x and the hypotheses that stand under it\<close>
  and pz_f_r: "pP x \<Longrightarrow> pz (pz_f x)"
  and pz_w1m_r: "(\<And>x. n = x \<Longrightarrow> pz (pz_f x)) \<Longrightarrow> pz (pz_w1m n)"
  and pz_w2c_r: "(\<And>x. fz n = x \<Longrightarrow> pz (pz_f x)) \<Longrightarrow> pz (pz_w2c n)"
  and pz_wa_r: "(\<And>x. a0 = x \<Longrightarrow> pz (pz_f x)) \<Longrightarrow> pz (pz_wa n)"
  and pz_wb_r: "(\<And>x. x = a0 \<Longrightarrow> pz (pz_f x)) \<Longrightarrow> pz (pz_wb n)"
  and pz_wc_r: "(\<And>x. x = n \<Longrightarrow> pz (pz_f x)) \<Longrightarrow> pz (pz_wc n)"
  and pz_wd_r: "(\<And>x. x \<in> {n} \<Longrightarrow> pz (pz_f x)) \<Longrightarrow> pz (pz_wd n)"
  and pz_we_r: "(\<And>x y. x = y \<Longrightarrow> pz (pz_g2 x y)) \<Longrightarrow> pz (pz_we n)"
  and pz_g2_r: "pQ2 x y \<Longrightarrow> pz (pz_g2 x y)"
  and qq: "pQ2 z z"
  and pz_wf_r: "(\<And>x :: nat. pB n \<Longrightarrow> pz (pz_h0 n)) \<Longrightarrow> pz (pz_wf n)"
  and pz_h0_r: "pP (n + 0) \<Longrightarrow> pz (pz_h0 n)"
  and pz_w4a_r: "(\<And>x. pB n \<Longrightarrow> n = x \<Longrightarrow> pz (pz_f x)) \<Longrightarrow> pz (pz_w4a n)"
  and pz_w4b_r: "(\<And>x y. n = x \<Longrightarrow> pz (pz_fy x y)) \<Longrightarrow> pz (pz_w4b n)"
  and pz_fy_r: "pPy x y \<Longrightarrow> pz (pz_fy x y)"
  and pz_w5a_r: "(\<And>x. pA x \<and> x = n \<Longrightarrow> pz (pz_fa x)) \<Longrightarrow> pz (pz_w5a n)"
  and pz_fa_r: "pA x \<Longrightarrow> pz (pz_fa x)"
  and pz_w5b_r: "(\<And>x. pA x \<and> x = n \<Longrightarrow> pz (pz_f x)) \<Longrightarrow> pz (pz_w5b n)"
  and pz_w5c_r: "(\<And>x. pA x \<and> x = n \<Longrightarrow> pz (pz_fx x)) \<Longrightarrow> pz (pz_w5c n)"
  and pz_fx_r: "pA (x + 0) \<Longrightarrow> pz (pz_fx x)"
  and pz_w6_r: "(\<And>p :: nat \<times> nat. pB n \<Longrightarrow> pz (pz_pr p)) \<Longrightarrow> pz (pz_w6 n)"
  and pz_pr_r: "pR2 p \<Longrightarrow> pz (pz_pr p)"
  and pr_ab: "pR2 (a, b)"
  \<comment> \<open>v is left by the rules\<close>
  and pz_w7_r: "(\<And>x. n = x \<Longrightarrow> pz (pz_f7 x)) \<Longrightarrow> pz (pz_w7 n)"
  and pz_f7_r: "pV x v \<Longrightarrow> pz (pz_f7 x)"
  and pz_cv_r: "(\<And>y. n = y \<Longrightarrow> pV y v) \<Longrightarrow> pz (pz_cv n)"
  \<comment> \<open>a condition that is not a Trueprop\<close>
  and pz_eqc_r: "fz (n + 0) \<equiv> fz n \<Longrightarrow> pz (pz_eqc n)"
  \<comment> \<open>a state that gives nothing to use: a rule on an implication that leaves ?X as a
    premise\<close>
  and imp_nu: "(pN 8 \<Longrightarrow> PROP X) \<equiv> (PROP X \<Longrightarrow> pT 8)"
  \<comment> \<open>a state reused in a run for values: a is left by the rule; the hypothesis pJ n is
    rewritten under a condition that a search of two goals proves, the condition pI a under one
    that a search of one goal proves\<close>
  and pz_vs_r: "pI a \<Longrightarrow> pL (a + 0) \<Longrightarrow> pz (pz_vs n)"
  and pJ_eq: "pz (pz_gd n) \<Longrightarrow> pJ n = pL n"
  and pz_gd_r: "pz (pz_g n) \<Longrightarrow> pz (pz_gd n)"
  and pI_eq: "pz (pz_e 3) \<Longrightarrow> pI n = pS n"
  and pz_e_r: "pz (pz_e n)"
  \<comment> \<open>a condition of two conjuncts\<close>
  and pz_cj_r: "pA (n + 0) \<and> pB (n + 0) \<Longrightarrow> pz (pz_cj n)"
  \<comment> \<open>records of stopped makings: conditions under five premises of a step each, that of
    pz_sv_r closed for the value of a after a condition that takes a step in the same closing;
    pz_sr_r needs pz (pz_sb n) first\<close>
  and pz_sv_r:
    "pS (a + 0) \<Longrightarrow>
      (pC (1 + 0) \<Longrightarrow> pC (2 + 0) \<Longrightarrow> pC (3 + 0) \<Longrightarrow> pC (4 + 0) \<Longrightarrow> pC (5 + 0) \<Longrightarrow> pA (a + 0)) \<Longrightarrow>
      pz (pz_sv n)"
  and pz_sq_r:
    "pz (pz_sv n) \<Longrightarrow>
      (pC (1 + 0) \<Longrightarrow> pC (2 + 0) \<Longrightarrow> pC (3 + 0) \<Longrightarrow> pC (4 + 0) \<Longrightarrow> pC (5 + 0) \<Longrightarrow> pB (n + 0)) \<Longrightarrow>
      (pC (1 + 0) \<Longrightarrow> pC (2 + 0) \<Longrightarrow> pC (3 + 0) \<Longrightarrow> pC (4 + 0) \<Longrightarrow> pC (5 + 0) \<Longrightarrow> pD (n + 0)) \<Longrightarrow>
      pz (pz_sq n)"
  and pz_sb_r:
    "(pC (1 + 0) \<Longrightarrow> pC (2 + 0) \<Longrightarrow> pC (3 + 0) \<Longrightarrow> pC (4 + 0) \<Longrightarrow> pC (5 + 0) \<Longrightarrow> pB (n + 0)) \<Longrightarrow>
      pz (pz_sb n)"
  and pz_sr_r: "pz (pz_sb n) \<Longrightarrow> pz (pz_sv n) \<Longrightarrow> pz (pz_sr n)"

declare pz_top_r [concept_intro] and pz_top0_r [concept_intro] and pz_sp_r [concept_intro]
  and pz_nest_r [concept_intro] and pz_two_r [concept_intro] and pz_g_r [concept_intro]
  and pz_one_r [concept_intro] and pz_c4_r [concept_intro] and pz_c4b_r [concept_intro]
  and pz_c2_r [concept_intro] and pz_c2b_r [concept_intro] and pz_h_r [concept_intro]
  and pz_v_r [concept_intro] and pz_b_r [concept_intro] and pz_p_r [concept_intro]
  and pz_r_r [concept_intro] and pz_fc_r [concept_intro] and pz_fc2_r [concept_intro]
  and pz_fv_r [concept_intro] and pz_fs_r [concept_intro] and pz_k_r [concept_intro]
  and pz_nc_r [concept_intro] and pz_f_r [concept_intro] and pz_w1m_r [concept_intro]
  and pz_w2c_r [concept_intro] and pz_wa_r [concept_intro] and pz_wb_r [concept_intro]
  and pz_wc_r [concept_intro] and pz_wd_r [concept_intro] and pz_we_r [concept_intro]
  and pz_g2_r [concept_intro] and pz_wf_r [concept_intro] and pz_h0_r [concept_intro]
  and pz_w4a_r [concept_intro] and pz_w4b_r [concept_intro] and pz_fy_r [concept_intro]
  and pz_w5a_r [concept_intro] and pz_fa_r [concept_intro] and pz_w5b_r [concept_intro]
  and pz_w5c_r [concept_intro] and pz_fx_r [concept_intro] and pz_w6_r [concept_intro]
  and pz_pr_r [concept_intro] and pz_w7_r [concept_intro] and pz_f7_r [concept_intro]
  and pz_cv_r [concept_intro] and pz_eqc_r [concept_intro] and pz_vs_r [concept_intro]
  and pz_gd_r [concept_intro] and pz_e_r [concept_intro] and pz_cj_r [concept_intro]
  and pz_sv_r [concept_intro] and pz_sq_r [concept_intro] and pz_sb_r [concept_intro]
  and pz_sr_r [concept_intro]

axiomatization
  pz_arg :: "nat \<Rightarrow> nat \<Rightarrow> 'a pz"
  and pz_val :: "nat \<Rightarrow> nat \<Rightarrow> 'a pz"
  and gz :: "nat \<Rightarrow> nat"
where
  pz_arg_try [concept_intro]: "pA (n + 0) \<Longrightarrow> pz (pz_arg n (fz n))"
  and pz_arg_r [concept_intro]: "pz (pz_arg n (gz n))"
  and pz_val_try [concept_intro]: "pA (n + 0) \<Longrightarrow> pz (pz_val n (fz n))"
  and pz_val_r [concept_intro]: "pz (pz_val n (gz a))"
  and fz_eq: "pB n \<Longrightarrow> fz n = gz n"

ML \<open>
local
  val out_path =
    Path.append (Resources.master_directory \<^theory>) (Path.basic "premise_states_test.out");
  val lines = Unsynchronized.ref ([]: string list);
  fun out s =
    (Unsynchronized.change lines (cons s);
     File.write out_path (cat_lines (rev (! lines)) ^ "\n"));
  fun expect label ok = if ok then () else error ("Failed: " ^ label);

  (*a search for the goal under the hypotheses, in force at its entrance, with the closing;
    with within, inside a counter of within simplifier steps, the closing simplifier without a
    bound of its own.  Whether it finds a derivation whose conditions are all closed (closed),
    one that leaves conditions (left) or none (failed), or the counter of within steps reached
    its bound (bound); the makings of premise states begun, the states found, those found or met
    that noted a search, and the records of stopped makings met; the goals told; the way that
    the call wrote last where a counter of goals stopped it, as the rules on it*)
  fun search_closing closing within ctxt0 hyps goal =
    let
      val (ths, ctxt1) =
        Assumption.add_assumes (map (Thm.cterm_of ctxt0 o S.goal ctxt0) hyps) ctxt0;
      val counters =
        {made = Unsynchronized.ref 0, found = Unsynchronized.ref 0, noted = Unsynchronized.ref 0,
          met = Unsynchronized.ref 0};
      val goals = Unsynchronized.ref 0;
      val ctxt2 =
        Concept_Search.with_premises ths ctxt1
        |> Concept.put_slot Concept.New_Table
        |> Concept_Search.count_premise_states_for_tests counters
        |> Concept_Search.count_goals_for_tests goals;
      fun run closing ctxt =
        let
          val (r, way, _) =
            Concept_Search.search_with_way {max_distance = NONE, closing = closing} ctxt
              (S.goal ctxt goal);
          val outcome =
            (case r of
              Concept_Reasoner.Found {value, ...} =>
                if null (#conditions (Concept_Search.tidy ctxt value)) then "closed" else "left"
            | Concept_Reasoner.Failed _ => "failed");
        in (outcome, map (fn {rule, ...}: Concept_Reasoner.entry => Thm.prop_of rule) way) end;
      val (outcome, way) =
        (case within of
          NONE => run closing ctxt2
        | SOME n =>
            the_default ("bound", [])
              (Simp_Steps.limited n (run (Concept_Search.simplifier NONE)) ctxt2));
    in
      {outcome = outcome, made = ! (#made counters), found = ! (#found counters),
       noted = ! (#noted counters), met = ! (#met counters), goals = ! goals, way = way}
    end;
  (*the same with the closing simplifier within bound steps*)
  fun search {bound, within} = search_closing (Concept_Search.simplifier (SOME bound)) within;
  fun check label r {outcome, made, found, noted, met} =
    let
      val text =
        label ^ ": " ^ #outcome r ^ "; states made " ^ string_of_int (#made r) ^ ", found " ^
        string_of_int (#found r) ^ ", noting a search " ^ string_of_int (#noted r) ^
        (if #met r = 0 then "" else ", records met " ^ string_of_int (#met r)) ^
        "; goals " ^ string_of_int (#goals r);
    in
      out text;
      expect text
        (#outcome r = outcome andalso #made r = made andalso #found r = found andalso
          #noted r = noted andalso #met r = met);
      r
    end;
  fun run_with settings label ctxt hyps goal {outcome, made, found, noted} =
    check label (search settings ctxt hyps goal)
      {outcome = outcome, made = made, found = found, noted = noted, met = 0};
  val run_case = run_with {bound = 400, within = NONE};
  (*the closing simplifier within bound steps, its solver watched: of each application, the
    conclusion of its subgoal, and the steps and goals that the counters of the closing have
    counted where it last gave a state or ended*)
  fun watched_closing bound log : Concept_Search.closing =
    let
      val {solver, ...} = Concept_Search.simplifier (SOME bound);
      val watched =
        Simplifier.mk_solver (Simplifier.solver_name solver) (fn ctxt => fn i => fn st =>
          let
            val concl = Logic.strip_assums_concl (Thm.term_of (Thm.cprem_of st i));
            val slot = Unsynchronized.ref (concl, 0, 0);
            val _ = Unsynchronized.change log (cons slot);
            fun read () =
              slot :=
                (concl, the_default 0 (Simp_Steps.count ctxt),
                  the_default 0 (Concept_Type.Goal_Count.count ctxt));
            fun go results =
              Seq.make (fn () =>
                let val result = Exn.result Seq.pull results in
                  read ();
                  (case Exn.release result of
                    SOME (st', results') => SOME (st', go results')
                  | NONE => NONE)
                end);
          in go (Simplifier.solver ctxt solver i st) end);
    in {solver = watched, bound = SOME bound} end;
  (*a search with that closing, its counts checked with the records met, and its closings in
    their order, each as c steps/goals*)
  fun run_watched bound label ctxt hyps goal counts closings =
    let
      val log = Unsynchronized.ref [];
      val r = check label (search_closing (watched_closing bound log) NONE ctxt hyps goal) counts;
      val shown =
        map (fn slot =>
            let val (c, steps, goals) = ! slot
            in S.show ctxt c ^ " " ^ string_of_int steps ^ "/" ^ string_of_int goals end)
          (rev (! log));
      val text = label ^ ", the closings: " ^ commas shown;
    in out text; expect (text ^ "\n  expected: " ^ commas closings) (shown = closings); r end;
  (*ctxt with the propositions facts assumed, into the lookup table, and simps assumed and simp
    rules; nothing is in force at the entrance*)
  fun with_facts facts simps ctxt =
    let
      val (ths, ctxt1) =
        Assumption.add_assumes (map (Thm.cterm_of ctxt o S.goal ctxt) facts) ctxt;
      val (sths, ctxt2) =
        Assumption.add_assumes (map (Thm.cterm_of ctxt1 o S.goal ctxt1) simps) ctxt1;
    in Concept_Reasoner.extract_concepts ths (Simplifier.add_simps sths ctxt2) end;
  (*asm_full_simp_tac on the subgoal itself, in ctxt: proved, the subgoals that it leaves, or
    no state*)
  fun simp_on_subgoal label ctxt subgoal expected =
    let
      val st = Goal.init (Thm.cterm_of ctxt (S.goal ctxt subgoal));
      val text =
        (case Seq.pull (asm_full_simp_tac ctxt 1 st) of
          SOME (st', _) =>
            if Thm.no_prems st' then "proved"
            else "left " ^ commas (map (S.show ctxt) (Thm.prems_of st'))
        | NONE => "no state");
      val line = label ^ ", asm_full_simp_tac on the subgoal: " ^ text;
    in out line; expect (line ^ "\n  expected: " ^ expected) (text = expected) end;
  val ctxt0 = \<^context>;
  val ctxt = Config.put Concept_Search.instantiate_rule_variables false ctxt0;
in

(*The literal rule spends one outer step on pA (n + 0) and fails.  Closing the argument
  equation under the same premise counts only on its own bound, also in a run for values.*)
local
  val arg_ctxt = Simplifier.add_simps @{thms fz_eq} ctxt;
  val solver = Concept_Fact.concept_fact_solver {instantiate = false};
  fun check_steps goal =
    let
      val prop = S.goal arg_ctxt ("pB n \<Longrightarrow> " ^ goal);
      val st = Goal.init (Thm.cterm_of arg_ctxt prop);
      fun solve c =
        (case Seq.pull (Simplifier.solver c solver 1 st) of
          SOME (st', _) => Thm.no_prems st'
        | NONE => false);
      fun check_run c n =
        let
          val (result, steps) = Simp_Steps.counting n solve c;
          val label = goal ^ ", outer bound " ^ string_of_int n ^ ", steps " ^ string_of_int steps;
        in
          (case result of
            Exn.Exn Simp_Steps.EXCEEDED => expect label (n = 0 andalso steps = 1)
          | _ => expect label (Exn.release result andalso n > 0 andalso steps = 1))
        end;
      val made = Unsynchronized.ref 0;
      val states =
        {made = Unsynchronized.ref 0, found = Unsynchronized.ref 0,
          noted = Unsynchronized.ref 0, met = Unsynchronized.ref 0};
      val cached = arg_ctxt |> Concept_Search.count_made_for_tests made
        |> Concept_Search.count_premise_states_for_tests states
        |> Concept.put_slot Concept.New_Table |> Concept.simp_entry;
      val _ = check_run cached 40;
      val _ = expect (goal ^ ", separate premise states")
        (! made > 0 andalso ! (#made states) = 2 andalso ! (#found states) = 0);
      (*A GC may break the pointer equality of the simpsets.  Retry only a miss.*)
      fun replay n =
        let fun hit _ = let val prior = ! made in check_run cached n; ! made = prior end
        in expect (goal ^ ", replay at " ^ string_of_int n) (exists hit (1 upto 3)) end;
      val _ = List.app replay [1, 2, 3, 4, 40];
      val uncached = Config.put Concept_Search.cache_for_tests false cached;
      val _ = List.app (check_run uncached) [0, 1, 2, 3, 4, 40];
      val (limited, steps) = Simp_Steps.counting 40 solve
        (Config.put Concept_Type.condition_solver_step_limit 0 uncached);
      val _ = expect (goal ^ ", no steps for the equation")
        (not (Exn.release limited) andalso steps = 1);
    in out (goal ^ ": one outer step with and without the cache") end;
in
val _ = check_steps "pz (pz_arg n (fz n) :: nat pz)";
val _ = check_steps "pz (pz_val n (fz n) :: nat pz)";
val _ = run_case "both closings have their own bound" arg_ctxt ["pB n"]
  "pz (pz_arg n (fz n) :: nat pz)" {outcome = "closed", made = 1, found = 1, noted = 0};
end;

(*C6: the first condition, pA (n + 0), has no variable; the second has the variables a, b that
  pz_top_r leaves, which its closing fixes, and the binder z of their type.  The context of the
  state of the first neither fixes them nor has its counter of bound names above them: the
  second closing makes a state of its own.  Without premise states: closed*)
val _ = run_case "two conditions under one premise list, the second with fixed variables" ctxt
  ["pA n", "pB n"] "pz (pz_top n)" {outcome = "closed", made = 2, found = 0, noted = 0};
(*the same, the second condition without variables: the state of the first serves it.  Without
  premise states: closed*)
val _ = run_case "two conditions under one premise list, without variables" ctxt
  ["pA n", "pB n"] "pz (pz_top0 n)" {outcome = "closed", made = 1, found = 1, noted = 0};
(*the same as two conjuncts of one condition, which one closing closes one after the other: the
  second conjunct finds the state of the first.  Without premise states: closed*)
val _ = run_case "two conjuncts of one condition" ctxt ["pA n", "pB n"] "pz (pz_cj n)"
  {outcome = "closed", made = 1, found = 1, noted = 0};

(*the looper of the call splits the hypothesis pR (if c then 1 else 2) after the simplification;
  without the split, nothing closes the condition.  Without premise states: closed, and left
  without the split*)
val _ = run_case "a hypothesis with if under an asm split"
  (Splitter.add_split @{thm if_split_asm} ctxt) ["pR (if c then 1 else 2)"] "pz (pz_sp n)"
  {outcome = "closed", made = 1, found = 0, noted = 0};
val _ = run_case "the same without the split" ctxt ["pR (if c then 1 else 2)"] "pz (pz_sp n)"
  {outcome = "left", made = 1, found = 0, noted = 0};

(*the simplifier rewrites the condition to the hypothesis, an implication nested three deep;
  the solvers at the end close it from the premise of the subgoal, the solver that looks up
  facts first.  Without premise states: closed*)
val _ = run_case "a hypothesis nested three deep, at the final lookup" ctxt
  ["pC n \<longrightarrow> pD n \<longrightarrow> pE n \<longrightarrow> pF n"] "pz (pz_nest n)"
  {outcome = "closed", made = 1, found = 0, noted = 0};

(*the hypothesis pK n is rewritten by pK_eq, whose condition the solver concept_fact proves by
  a search: the making starts it, and the second condition, in the same situation, finds the
  state and notes a search (as the memo of closings requires).  The goals told are those of the
  call without premise states, 3 (C3: the goals of the making are charged to the second
  closing, as a hit of the cache of searches charges them)*)
val two = run_case "two conditions under a hypothesis whose making starts a search"
  (Simplifier.add_simps @{thms pK_eq} ctxt) ["pK n"] "pz (pz_two n)"
  {outcome = "closed", made = 1, found = 1, noted = 1};
val _ = expect "the goals of a making closing" (#goals two = 3);

(*C2: the condition pM (n + 0), which nothing closes, is met first beside pL (n + 0), whose
  making starts a search, and then under pz_h n, in another situation.  The first closing of
  pM (n + 0) finds the state and notes a search, so its memo holds in its situation alone: under
  pz_h n the closing runs again and makes a state of its own.  The goals told are those of the
  call without premise states, 6 (4 where the closing that finds the state notes no search)*)
val c2 = run_case "a memo restricted to its situation by a state found"
  (Simplifier.add_simps @{thms pK_eq} ctxt) ["pK n"] "pz (pz_c2 n)"
  {outcome = "left", made = 3, found = 1, noted = 1};
val _ = expect "the goals of a memo restricted to its situation" (#goals c2 = 6);

(*C4: the subgoal pB n ==> pC (n + 0) of the condition of pz_c4_r under the hypothesis pA n,
  and that of the condition pC (n + 0) under the wrapper pB n: the same subgoal, with one
  hypothesis in force and with two, two states.  Without premise states: closed*)
val _ = run_case "the same premises, in force or the condition's own"
  (Simplifier.add_simps @{thms pC_ab} ctxt) ["pA n"] "pz (pz_c4 n)"
  {outcome = "closed", made = 2, found = 0, noted = 0};

(*records of stopped makings (premise_rewriting, Stopped), the closing within 3 steps.  Each
  closing is shown with the steps and goals that the counters of the closing have at its end.
  The call without records has the same outcome, goals told and closings, and makes again where
  a record is met.
  C5: each hypothesis pC (i + 0) takes a step: the making of the state of the first condition
  counts steps alone, starts no search and goes beyond the bound; it is recorded with the room
  3.  The second condition, with the room 3, meets the record and is charged 4 steps, as its
  making would be.  Without premise states: left.  Without records: 2 makings*)
val pcs = map (fn i => "pC (" ^ string_of_int i ^ " + 0)") (1 upto 5);
val _ =
  run_watched 3 "a making beyond the bound of the closing" ctxt pcs "pz (pz_top0 n)"
    {outcome = "left", made = 1, found = 0, noted = 0, met = 1}
    ["pA (n + 0) 4/0", "pB (n + 0) 4/0"];
(*a record of steps alone, not met with more room: pz (pz_sq n) needs pz (pz_sv n), whose two
  conditions are run together for the value of a under the hypothesis pS 3.  The first takes a
  step; the making for the premises of the second, which are those of the two conditions of
  pz_sq_r, is stopped with the room 2 and recorded.  pB (n + 0), with the room 3, does not meet
  that record: its making runs, is stopped too, and is recorded too.  pA (:000 + 0), a fixed,
  closed alone, and pD (n + 0), each with the room 3, meet the record of pB (n + 0).  Of the 4
  makings, two are for pS 3 alone.  Without records: 6 makings*)
val _ =
  run_watched 3 "a record of steps alone, not met with more room" ctxt0 ["pS 3"] "pz (pz_sq n)"
    {outcome = "left", made = 4, found = 0, noted = 0, met = 2}
    ["pS (?a + 0) 1/0", "pA (3 + 0) 4/0", "pS (:000 + 0) 1/0", "pB (n + 0) 4/0",
     "pA (:000 + 0) 4/0", "pD (n + 0) 4/0"];
(*a record of steps alone, not met with less room: pz (pz_sr n) needs pz (pz_sb n) first, whose
  condition pB (n + 0), with the room 3, is stopped and recorded.  Then the two conditions of
  pz_sv_r are run together for the value of a: after the step of the first, pA (3 + 0), on the
  same premises with the room 2, does not meet that record; its making runs.  pA (:000 + 0),
  with the room 3, meets the record of pB (n + 0).  Without records: 5 makings*)
val _ =
  run_watched 3 "a record of steps alone, not met with less room" ctxt0 ["pS 3"] "pz (pz_sr n)"
    {outcome = "left", made = 4, found = 0, noted = 0, met = 1}
    ["pB (n + 0) 4/0", "pS (?a + 0) 1/0", "pA (3 + 0) 4/0", "pS (:000 + 0) 1/0",
     "pA (:000 + 0) 4/0"];
(*a record of a making that started a search: the hypothesis pK n is rewritten by pK_eq, whose
  condition a search of one goal proves, before the steps of the pC (i + 0) go beyond the
  bound.  The record of the first closing of pA (n + 0) holds only where the step of pz_top0_r
  is tried; where the open conditions are read, pA (n + 0) makes again, and pB (n + 0) meets
  that record: the room on the steps is 3, as recorded, and with concept_fact_goal_limit 4 the
  room on the goals is 1, the goal that the making counted.  It is charged that goal and 4
  steps, and notes a search.  With the limit 3 the room on the goals is 0: pB (n + 0) makes
  again, and the counter of goals refuses the goal of its search.  Without records: 3 makings,
  and 3*)
val kctxt = Simplifier.add_simps @{thms pK_eq} ctxt;
val _ =
  run_watched 3 "a record with a search, met with the room on the goals that it counted"
    (Config.put Concept_Search.goal_limit 4 kctxt) ("pK n" :: pcs) "pz (pz_top0 n)"
    {outcome = "left", made = 2, found = 0, noted = 1, met = 1}
    ["pA (n + 0) 4/1", "pA (n + 0) 4/1", "pB (n + 0) 4/1"];
val _ =
  run_watched 3 "a record with a search, not met with less room on the goals"
    (Config.put Concept_Search.goal_limit 3 kctxt) ("pK n" :: pcs) "pz (pz_top0 n)"
    {outcome = "left", made = 3, found = 0, noted = 0, met = 0}
    ["pA (n + 0) 4/1", "pA (n + 0) 4/1", "pB (n + 0) 0/1"];
(*a record of a making that the counter of goals stopped: with
  concept_fact_condition_solver_goal_limit 0 a closing has no room for a goal, and after the step
  of pC (1 + 0) the search for the condition of pK_eq is refused its goal.  As above, pB (n + 0)
  meets the record of pA (n + 0) where the open conditions are read: the room on the goals is 0,
  as recorded, and that on the steps 3, at least what the making counted; it notes a search.
  Without records: 3 makings*)
val _ =
  run_watched 3 "a record of a making stopped on the goals"
    (Config.put Concept_Search.condition_solver_goal_limit 0 kctxt) ["pC (1 + 0)", "pK n"]
    "pz (pz_top0 n)" {outcome = "left", made = 2, found = 0, noted = 1, met = 1}
    ["pA (n + 0) 2/1", "pA (n + 0) 2/1", "pB (n + 0) 2/1"];

(*the room of the counters: inside a counter of simplifier steps, the closing without a bound
  of its own.  With 6 steps, after the first condition the room is below the steps of the
  state: the second makes a state again and reaches the bound, where the call without premise
  states reaches it too.  With 10 steps the state fits, and the search closes both conditions;
  without premise states the bound is reached (fewer steps)*)
val hyps_c1 = ["pC (1 + 0)", "pC (2 + 0)", "pA n", "pB n"];
val _ =
  run_with {bound = 400, within = SOME 6} "a found state beyond the room of the steps" ctxt
    hyps_c1 "pz (pz_top0 n)" {outcome = "bound", made = 2, found = 0, noted = 0};
val _ =
  run_with {bound = 400, within = SOME 10} "a found state within the room of the steps" ctxt
    hyps_c1 "pz (pz_top0 n)" {outcome = "closed", made = 1, found = 1, noted = 0};

(*the room of the counters: with concept_fact_goal_limit 2, the goals of the state that the
  second condition would find are beyond the room: it makes a state again, whose search the
  counter of goals stops.  The way that the call wrote last is that of the call without premise
  states: the step of pz_two_r.  Without premise states: failed*)
val goal_bound =
  run_case "a found state beyond the room of the goals"
    (Config.put Concept_Search.goal_limit 2 (Simplifier.add_simps @{thms pK_eq} ctxt))
    ["pK n"] "pz (pz_two n)" {outcome = "failed", made = 2, found = 0, noted = 0};
val _ =
  expect "the way at the bound of the goals"
    (eq_list (op aconv) (#way goal_bound, [Thm.prop_of @{thm pz_two_r}]));

(*a hypothesis that becomes False: the condition is closed by FalseE on it.  Without premise
  states: closed*)
val _ = run_case "a hypothesis that becomes False" (Simplifier.add_simps @{thms pG_false} ctxt)
  ["pG n"] "pz (pz_one 3)" {outcome = "closed", made = 1, found = 0, noted = 0};
(*the same under the condition fz (n + 0) == fz n, which is not a Trueprop: FalseE does not
  apply, and the end goes on as asm_full_simp_tac ends, where the solver that looks up facts,
  tried first, closes fz n == fz n by reflexivity (reflexive_thm); on the subgoal as written it
  cannot, fz (n + 0) not being fz n.  Without premise states: closed, by the same solver*)
val _ =
  run_case "a hypothesis that becomes False, a condition that is not a Trueprop"
    (Simplifier.add_simps @{thms pG_false} ctxt) ["pG n"] "pz (pz_eqc n)"
    {outcome = "closed", made = 1, found = 0, noted = 0};

(*runs for values on the state path.  The condition pS (?a + 0) becomes pS ?a, which the final
  lookup closes by the hypothesis pS 3.  The condition ?R n ==> pT n, whose conclusion becomes
  True, and ?U n under pG n, which becomes False, are closed without a value for R or U, as the
  call without premise states closes them: the goals told are its own, 14 and 17 (17 and 20
  where the solvers at the end instantiate R and U).  Without premise states: closed*)
val _ = run_case "runs for values: a value from a hypothesis" ctxt0 ["pA n", "pS 3"]
  "pz (pz_v n)" {outcome = "closed", made = 1, found = 0, noted = 0};
val true_concl =
  run_case "runs for values: a condition that becomes True"
    (Simplifier.add_simps @{thms pT_true} ctxt0) ["pA n"] "pz (pz_b n)"
    {outcome = "closed", made = 1, found = 0, noted = 0};
val _ = expect "the goals of a condition that becomes True" (#goals true_concl = 14);
val false_hyp =
  run_case "runs for values: a hypothesis that becomes False"
    (Simplifier.add_simps @{thms pG_false} ctxt0) ["pG n"] "pz (pz_p n)"
    {outcome = "closed", made = 1, found = 0, noted = 0};
val _ = expect "the goals of a hypothesis that becomes False" (#goals false_hyp = 17);
(*a state reused in a run for values: the conditions pI ?a and pL (?a + 0) are solved together,
  in that order.  The first makes the state: its making proves the condition of pJ_eq by a
  search of two goals, pz (pz_gd 3) and then pz (pz_g 3) by pz_gd_r; then pI ?a is rewritten by
  pI_eq, whose condition a search of one goal proves, and the final lookup gives ?a the value 3
  from the hypothesis pS 3.  The second finds the state, is charged its 2 goals and notes a
  search.  The goals told are those of the call without premise states, 8: the goal, the 3 of
  the two searches, the 2 charged, the solution, and the step with the value, which counts as a
  goal of the call.  With a limit of 6 goals, 4 are told before the second condition (the goal,
  those of the two searches), the state fits the room of 2 and is charged, and the solution,
  which writes no way, reaches the bound.  The way that the call wrote last is then the one that
  the found state writes, that of the last goal of its making's search, pz_gd_r before the step
  of pz_vs_r; the search of pI_eq wrote the step alone after it.  The call without premise
  states writes the same where its second closing hits the cache of searches.  Without premise
  states: closed, and failed at 6*)
val reused =
  run_case "runs for values: a state reused" (Simplifier.add_simps @{thms pJ_eq pI_eq} ctxt0)
    ["pJ 3", "pS 3"] "pz (pz_vs n)" {outcome = "closed", made = 1, found = 1, noted = 1};
val _ = expect "the goals of a state reused in a run for values" (#goals reused = 8);
val reused_bound =
  run_case "runs for values: a state reused, at the bound of the goals"
    (Config.put Concept_Search.goal_limit 6 (Simplifier.add_simps @{thms pJ_eq pI_eq} ctxt0))
    ["pJ 3", "pS 3"] "pz (pz_vs n)" {outcome = "failed", made = 1, found = 1, noted = 1};
val _ =
  expect "the way of a found state at the bound of the goals"
    (eq_list (op aconv)
      (#way reused_bound, [Thm.prop_of @{thm pz_gd_r}, Thm.prop_of @{thm pz_vs_r}]));

(*fits_closing, by cause.  The counter of bound names: the second condition has the parameter
  x, which its closing fixes.  A variable: the variable ?c of the second condition, fixed as
  ?a of the first is fixed, has another type.  A sort: the type variables of the two conditions,
  fixed as one name, have two sorts.  Each time the second closing makes a state of its own.
  The variables a, b of the first condition and a of the second, fixed alike: the second
  closing uses the state of the first.  Without premise states: closed*)
val _ = run_case "fits_closing: the counter of bound names" ctxt ["pA n", "pB n"] "pz (pz_fc n)"
  {outcome = "closed", made = 2, found = 0, noted = 0};
val _ = run_case "fits_closing: the type of a variable" ctxt ["pA n", "pB n"] "pz (pz_fv n)"
  {outcome = "closed", made = 2, found = 0, noted = 0};
val _ = run_case "fits_closing: the sort of a type variable" ctxt ["pA n", "pB n"] "pz (pz_fs n)"
  {outcome = "closed", made = 2, found = 0, noted = 0};
val _ = run_case "fits_closing: fixed variables that fit" ctxt ["pA n", "pB n"] "pz (pz_k n)"
  {outcome = "closed", made = 1, found = 1, noted = 0};

(*accepted differences.  imp7 takes pA 7 away while the hypotheses are processed, before the
  condition pQ (7 + 0) is rewritten, so q7 cannot be used: left; closed without premise
  states.  With pA 7 itself a simp rule: closed*)
val _ = run_case "a user rule with an implication on its left"
  (Simplifier.add_simps @{thms imp7 q7} ctxt) ["pA 7"] "pz (pz_one 7)"
  {outcome = "left", made = 1, found = 0, noted = 0};
val _ = run_case "the same, pA 7 a simp rule"
  (Simplifier.add_simps @{thms imp7 q7 p7} ctxt)
  ["pA 7"] "pz (pz_one 7)" {outcome = "closed", made = 1, found = 0, noted = 0};
(*400 unrelated hypotheses: the condition pQ (3 + 0) becomes True in two steps, and the
  hypotheses take none.  Without premise states each hypothesis takes a step after it: the bound
  of 400 steps is reached, left*)
val _ = run_case "400 unrelated hypotheses" (Simplifier.add_simps @{thms q3} ctxt)
  (map (fn i => "pA " ^ string_of_int (1000 + i)) (1 upto 400)) "pz (pz_one 3)"
  {outcome = "closed", made = 1, found = 0, noted = 0};
(*a state without a context: imp_nc takes the premises and the conclusion away in one step, the
  state's equation has no ?X, and each condition is closed by the equation within a bound of 1
  step; the second uses the state.  Without premise states the condition is rewritten first, 2
  steps: left*)
val _ =
  run_with {bound = 1, within = NONE} "a state without a context"
    (Simplifier.add_simps @{thms imp_nc} ctxt) ["pN 9"] "pz (pz_nc n)"
    {outcome = "closed", made = 1, found = 1, noted = 0};
(*a state that gives nothing to use: imp_nu turns pN 8 ==> PROP ?X into PROP ?X ==> pT 8, so
  the making leaves ?X as a premise and no context goes with it.  The trying of the step stops
  at the first condition, which stays open: its closing makes the state, pays the making and
  then runs the call without premise states.  The reading of both open conditions, where no goal
  is under way, runs two more closings in another situation: they find the state, though its
  making started a search, nothing of it is used, and they run that call.  The making proves the
  condition of pK_eq by a search of one goal: the goals told are those of the call without
  premise states, 4 (the goal, and one for each of the three closings), and that goal once more,
  5; a charge of the closings that find the state would make 7.  Without premise states: left*)
val nothing =
  run_case "a state that gives nothing to use" (Simplifier.add_simps @{thms pK_eq imp_nu} ctxt)
    ["pK n", "pN 8"] "pz (pz_nc n)" {outcome = "left", made = 1, found = 2, noted = 0};
val _ = expect "the goals of a state that gives nothing to use" (#goals nothing = 5);

(*T1-T7: the rules and procedures on the binders of the subgoal's parameters are not tried in
  the rewriting by a premise state.  A wrapper !!x. H ==> _ gives the condition the subgoal
  !!x. H ==> c; nothing is in force at the entrance.  Without premise states, the outcome
  measured on 96ced36 is stated with each; what asm_full_simp_tac makes of the subgoal itself,
  in the context of the case, is checked: where it leaves a condition that a fact states, the
  solver that looks up facts closes it at the end of the closing without premise states.
  T1: the first hypothesis m = x, m not a constant; the fact or simp rule pP m.  The equation is
  the rewrite rule from m to x, and pP x is left.  Without premise states: closed (subst_all
  gives pP m)*)
val _ = run_case "T1: m = x, the fact pP m" (with_facts ["pP m"] [] ctxt) [] "pz (pz_w1m m)"
  {outcome = "left", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T1: m = x, the fact pP m" (with_facts ["pP m"] [] ctxt)
  "\<And>x. m = x \<Longrightarrow> pP x" "left pP m";
val _ = run_case "T1: m = x, the simp rule pP m" (with_facts [] ["pP m"] ctxt) [] "pz (pz_w1m m)"
  {outcome = "left", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T1: m = x, the simp rule pP m" (with_facts [] ["pP m"] ctxt)
  "\<And>x. m = x \<Longrightarrow> pP x" "proved";
(*T2: the same with the compound term fz m.  Without premise states: closed*)
val _ = run_case "T2: fz m = x, the fact pP (fz m)" (with_facts ["pP (fz m)"] [] ctxt) []
  "pz (pz_w2c m)" {outcome = "left", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T2: fz m = x, the fact pP (fz m)" (with_facts ["pP (fz m)"] [] ctxt)
  "\<And>x. fz m = x \<Longrightarrow> pP x" "left pP (fz m)";
val _ = run_case "T2: fz m = x, the simp rule pP (fz m)" (with_facts [] ["pP (fz m)"] ctxt) []
  "pz (pz_w2c m)" {outcome = "left", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T2: fz m = x, the simp rule pP (fz m)" (with_facts [] ["pP (fz m)"] ctxt)
  "\<And>x. fz m = x \<Longrightarrow> pP x" "proved";
(*T3: closed as without premise states.  a0 = x with a0 a constant is turned round to the rule
  from x to a0; x = a0, x = m and x \<in> {m} (made x = m) are rules from x; with two parameters,
  x = y is the rule from x to y and qq closes pQ2 y y; a parameter in neither the hypothesis nor
  the condition stays, and changes nothing*)
val _ = run_case "T3: a0 = x" (with_facts ["pP a0"] [] ctxt) [] "pz (pz_wa m)"
  {outcome = "closed", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T3: a0 = x" (with_facts ["pP a0"] [] ctxt)
  "\<And>x. a0 = x \<Longrightarrow> pP x" "left pP a0";
val _ = run_case "T3: x = a0" (with_facts ["pP a0"] [] ctxt) [] "pz (pz_wb m)"
  {outcome = "closed", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T3: x = a0" (with_facts ["pP a0"] [] ctxt)
  "\<And>x. x = a0 \<Longrightarrow> pP x" "left pP a0";
val _ = run_case "T3: x = m" (with_facts ["pP m"] [] ctxt) [] "pz (pz_wc m)"
  {outcome = "closed", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T3: x = m" (with_facts ["pP m"] [] ctxt)
  "\<And>x. x = m \<Longrightarrow> pP x" "left pP m";
val _ = run_case "T3: x \<in> {m}" (with_facts ["pP m"] [] ctxt) [] "pz (pz_wd m)"
  {outcome = "closed", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T3: x \<in> {m}" (with_facts ["pP m"] [] ctxt)
  "\<And>x. x \<in> {m} \<Longrightarrow> pP x" "left pP m";
val _ = run_case "T3: two parameters, x = y" (Simplifier.add_simps @{thms qq} ctxt) []
  "pz (pz_we m)" {outcome = "closed", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T3: two parameters, x = y" (Simplifier.add_simps @{thms qq} ctxt)
  "\<And>x y. x = y \<Longrightarrow> pQ2 x y" "proved";
val _ = run_case "T3: a parameter in neither" (with_facts ["pP m"] [] ctxt) [] "pz (pz_wf m)"
  {outcome = "closed", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T3: a parameter in neither" (with_facts ["pP m"] [] ctxt)
  "\<And>x :: nat. pB m \<Longrightarrow> pP (m + 0)" "left pB m \<Longrightarrow> pP m";
(*T4: the equation m = x behind the hypothesis pB m, and with the parameter y after x: subst_all
  and defined_all do not act there without premise states either; asm_full_simp_tac leaves the
  condition, and rewrites pB m to pB x by the rule from m to x.  Without premise states: left,
  both*)
val _ = run_case "T4: pB m before m = x, the fact pP m" (with_facts ["pP m"] [] ctxt) []
  "pz (pz_w4a m)" {outcome = "left", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T4: pB m before m = x, the fact pP m" (with_facts ["pP m"] [] ctxt)
  "\<And>x. pB m \<Longrightarrow> m = x \<Longrightarrow> pP x"
  "left \<And>x. \<lbrakk>pB x; m = x\<rbrakk> \<Longrightarrow> pP x";
val _ = run_case "T4: pB m before m = x, the simp rule pP m" (with_facts [] ["pP m"] ctxt) []
  "pz (pz_w4a m)" {outcome = "left", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T4: pB m before m = x, the simp rule pP m" (with_facts [] ["pP m"] ctxt)
  "\<And>x. pB m \<Longrightarrow> m = x \<Longrightarrow> pP x"
  "left \<And>x. \<lbrakk>pB x; m = x\<rbrakk> \<Longrightarrow> pP x";
val _ = run_case "T4: the parameter y after x" (with_facts [] ["\<And>z. pPy m z"] ctxt) []
  "pz (pz_w4b m)" {outcome = "left", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T4: the parameter y after x" (with_facts [] ["\<And>z. pPy m z"] ctxt)
  "\<And>x y. m = x \<Longrightarrow> pPy x y" "left \<And>x y. m = x \<Longrightarrow> pPy x y";
(*T5: the hypothesis pA x \<and> x = m.  With the condition pA x, the solver that looks up facts
  closes the subgoal from the conjunct pA x as it stands, before the simplifier: no state is
  made.  With pA (x + 0), which it does not close so, the condition becomes pA m under the rule
  from x to m and is left; without premise states defined_all gives pA m ==> pA m.  With pP x and
  the fact pP m: closed.  Without premise states: closed, all three*)
val _ = run_case "T5: a conjunction, the condition pA x" ctxt [] "pz (pz_w5a m)"
  {outcome = "closed", made = 0, found = 0, noted = 0};
val _ = simp_on_subgoal "T5: a conjunction, the condition pA x" ctxt
  "\<And>x. pA x \<and> x = m \<Longrightarrow> pA x" "proved";
val _ = run_case "T5: a conjunction, the condition pA (x + 0)" ctxt [] "pz (pz_w5c m)"
  {outcome = "left", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T5: a conjunction, the condition pA (x + 0)" ctxt
  "\<And>x. pA x \<and> x = m \<Longrightarrow> pA (x + 0)" "proved";
val _ = run_case "T5: a conjunction, the condition pP x, the fact pP m"
  (with_facts ["pP m"] [] ctxt) [] "pz (pz_w5b m)"
  {outcome = "closed", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T5: a conjunction, the condition pP x, the fact pP m"
  (with_facts ["pP m"] [] ctxt) "\<And>x. pA x \<and> x = m \<Longrightarrow> pP x"
  "left pA m \<Longrightarrow> pP m";
(*T6: a user's rule on the binder, split_paired_all, which would make the pair parameter p two:
  pR2 p is left.  Without premise states: closed*)
val _ = run_case "T6: split_paired_all" (Simplifier.add_simps @{thms split_paired_all pr_ab} ctxt)
  [] "pz (pz_w6 m)" {outcome = "left", made = 1, found = 0, noted = 0};
val _ = simp_on_subgoal "T6: split_paired_all"
  (Simplifier.add_simps @{thms split_paired_all pr_ab} ctxt)
  "\<And>p :: nat \<times> nat. pB m \<Longrightarrow> pR2 p" "proved";
(*T7, runs for values.  The wrapper of T1 with v left by the rule: in a run for values the
  wrapper's parameter is a free variable, and the condition pV x ?v is left; without premise
  states: left.  The condition !!y. m = y ==> pV y ?v binds y itself: the fact pV m 3 gives no
  value, left; without premise states subst_all gives pV m ?v, and the fact gives 3: closed*)
val _ = run_case "T7: the wrapper of T1, v left" (with_facts ["pV m 3"] [] ctxt0) []
  "pz (pz_w7 m)" {outcome = "left", made = 2, found = 0, noted = 0};
val _ = simp_on_subgoal "T7: the wrapper of T1, v left" (with_facts ["pV m 3"] [] ctxt0)
  "m = x \<Longrightarrow> pV x ?v" "left m = x \<Longrightarrow> pV x ?v";
val _ = run_case "T7: a condition that binds y, v left" (with_facts ["pV m 3"] [] ctxt0) []
  "pz (pz_cv m)" {outcome = "left", made = 2, found = 0, noted = 0};
val _ = simp_on_subgoal "T7: a condition that binds y, v left" (with_facts ["pV m 3"] [] ctxt0)
  "\<And>y. m = y \<Longrightarrow> pV y ?v" "left pV m ?v";

end
\<close>

end
