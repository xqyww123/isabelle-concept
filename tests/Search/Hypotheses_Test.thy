theory Hypotheses_Test
  imports Search_Test
begin

text \<open>A condition is closed with everything that holds where it stands
  (ai-artifacts/concept_wrapper_hypotheses_report_2026-11-29.md, section 5): its subgoal, the
  condition under the parameters and the hypotheses in force at its goal, is handed to the
  solver of the call; a goal is known by its own proposition together with those hypotheses; a
  goal solved without conditions serves the goals of its proposition at which what its solution
  uses is in force.

  The closing is the ready-made simplifier within 400 steps, the default of the call sites of
  the package, except where a case
  says otherwise.  The concept kc and its constants are this theory's own; the cases of twin_grp
  and twin2_grp take those of Search_Test as they are, the other cases on grp have constants of
  their own.  concept_fact.ML is loaded for the proof method and the attribute.

  Everything is written to hypotheses_test.out in this directory, each line at once; an error is
  written instead of failing the theory, and the checks at the end then fail.  The expected
  results stated with the cases are those of the old search; they hold on the new one.\<close>


text \<open>The tests of the search use procedures of their own in the place of the solver
  concept_fact, which that file puts into the simpset of the theory; it is switched off here,
  and on in the cases of simp.\<close>

declare [[concept_fact_solver_in_simp = false]]

concept 'a kc = kv :: 'a

text \<open>T9 and T13: a rule whose premise stands under the hypothesis i < n, and an entry that asks
  for it.  T10b: two hypotheses, one of a parameter that the goal lacks; a hypothesis on a
  parameter that the goal lacks.  A hypothesis that the simplifier splits.  T11: a cycle through
  a wrapper, with one pair of a rule and a projection, then with two.  T12: a variable that only
  a hypothesis has.  T7, T8 and a literal premise: premises of the proof goal.  T17: a local
  equation rewrites a condition away from the form of a fact.  hn_kc: a condition with a
  parameter of its own, which stands under the wrapper of r5.\<close>

axiomatization mk5 :: "nat \<Rightarrow> (nat \<Rightarrow> 'a kc) \<Rightarrow> 'a kc"
    and F5 :: "nat \<Rightarrow> 'a kc"
    and n5 :: nat
    and mk8 :: "nat \<Rightarrow> (nat \<Rightarrow> 'a kc) \<Rightarrow> 'a kc"
    and F8 :: "nat \<Rightarrow> 'a kc"
    and n8 :: nat
    and sq :: "nat \<Rightarrow> 'a kc"
    and n9 :: nat
    and mki :: "nat set \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> 'a kc) \<Rightarrow> 'a kc"
    and Fi :: "nat \<Rightarrow> 'a kc"
    and Ai :: "nat set"
    and Bi :: "nat set"
    and m11 :: "nat \<Rightarrow> (nat \<Rightarrow> 'a kc) \<Rightarrow> 'a kc"
    and m12 :: "nat \<Rightarrow> (nat \<Rightarrow> 'a kc) \<Rightarrow> 'a kc"
    and s11 :: "nat \<Rightarrow> 'a kc"
    and s13 :: "nat \<Rightarrow> 'a kc"
    and mk7 :: "(nat \<Rightarrow> 'a kc) \<Rightarrow> 'a kc"
    and G7 :: "nat \<Rightarrow> 'a kc"
    and H7 :: "nat \<Rightarrow> 'a kc"
    and cw :: "nat \<Rightarrow> 'a kc"
    and cP :: "nat \<Rightarrow> bool"
    and iv :: "'c::order \<Rightarrow> 'c \<Rightarrow> 'a kc"
    and jv :: "nat \<Rightarrow> nat \<Rightarrow> 'a kc"
    and rq :: "'e \<Rightarrow> 'e set \<Rightarrow> 'a kc"
    and Q17 :: "nat \<Rightarrow> bool"
    and f17 :: "nat \<Rightarrow> nat"
    and g17 :: "nat \<Rightarrow> nat \<Rightarrow> 'a kc"
    and mk17 :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a kc) \<Rightarrow> 'a kc"
    and mk17b :: "nat \<Rightarrow> (nat \<Rightarrow> 'a kc) \<Rightarrow> 'a kc"
    and allg :: "(nat \<Rightarrow> 'a kc) \<Rightarrow> 'a kc"
    and gk :: "nat \<Rightarrow> 'a kc"
    and cQ :: "nat \<Rightarrow> bool"
    and zz :: "nat \<Rightarrow> 'a kc"
    and jz :: "nat \<Rightarrow> 'a kc"
    and h15 :: "nat \<Rightarrow> nat \<Rightarrow> 'a kc"
    and m15 :: "nat \<Rightarrow> nat \<Rightarrow> 'a kc"
    and g15 :: "nat \<Rightarrow> 'a kc"
    and top15 :: "nat \<Rightarrow> nat \<Rightarrow> 'a kc"
    and jy :: "nat \<Rightarrow> 'a kc"
    and jn :: "nat \<Rightarrow> 'a kc"
    and jw :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> 'a kc"
    and je :: "nat \<Rightarrow> nat"
    and cJP :: "nat \<Rightarrow> bool"
    and cJQ :: "nat \<Rightarrow> bool"
    and cJA :: "nat \<Rightarrow> bool"
    and hn :: "nat \<Rightarrow> 'a kc"
    and cU :: "nat \<Rightarrow> bool"
    and cV :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  where r5: "(\<And>i. i < n5r \<Longrightarrow> kc (F5r i)) \<Longrightarrow> kc (mk5 n5r F5r)"
    and f5: "i5 < n5 \<Longrightarrow> kc (F5 i5)"
    and r8: "(\<And>i j. \<lbrakk>i < n8r; j < i\<rbrakk> \<Longrightarrow> kc (F8r j)) \<Longrightarrow> kc (mk8 n8r F8r)"
    and f8: "j8 < n8 \<Longrightarrow> kc (F8 j8)"
    and sqp: "0 < msq \<Longrightarrow> kc (sq msq)"
    and ri: "(\<And>i. i \<in> Ari \<inter> Bri \<Longrightarrow> kc (Fri i)) \<Longrightarrow> kc (mki Ari Bri Fri)"
    and fi: "ifi \<in> Ai \<Longrightarrow> kc (Fi ifi)"
    and r11: "(\<And>i. i < n11 \<Longrightarrow> kc (F11 i)) \<Longrightarrow> kc (m11 n11 F11)"
    and r12: "(\<And>i. i < n12 \<Longrightarrow> kc (F12 i)) \<Longrightarrow> kc (m12 n12 F12)"
    and p11: "kc (m11 3 (\<lambda>i. s11 Y11)) \<Longrightarrow> kc (s11 Y11)"
    and p13a: "kc (m11 3 (\<lambda>i. s13 Y13a)) \<Longrightarrow> kc (s13 Y13a)"
    and p13b: "kc (m12 3 (\<lambda>i. s13 Y13b)) \<Longrightarrow> kc (s13 Y13b)"
    and rgen: "(\<And>i. i < m \<Longrightarrow> kc (Fgen i)) \<Longrightarrow> kc (mk7 Fgen)"
    and g7: "0 \<le> ig7 \<Longrightarrow> kc (G7 ig7)"
    and h7: "ih7 < 5 \<Longrightarrow> kc (H7 ih7)"
    and cw_kc: "cP xcw \<Longrightarrow> kc (cw xcw)"
    and iv_kc: "aiv \<le> civ \<Longrightarrow> kc (iv aiv civ)"
    and jv_kc: "ijv \<le> njv \<Longrightarrow> kc (jv ijv njv)"
    and rq_kc: "arq \<in> Arq \<Longrightarrow> kc (rq arq Arq)"
    and r17: "(\<And>x. a17 = b17 \<Longrightarrow> kc (G17 x)) \<Longrightarrow> kc (mk17 a17 b17 G17)"
    and r17b: "(\<And>x. kc (G17b x)) \<Longrightarrow> kc (mk17b a17b G17b)"
    and e17: "Q17 (f17 (ae17 + 0)) \<Longrightarrow> kc (g17 ae17 xe17)"
    and pw: "(\<And>i. kc (Fpw i)) \<Longrightarrow> kc (allg Fpw)"
    and rs: "(cQ xrs \<Longrightarrow> kc (gk xrs)) \<Longrightarrow> kc (gk xrs)"
    and pc: "cQ xpc \<Longrightarrow> kc (gk xpc)"
    and sg: "0 \<le> (k::nat) \<Longrightarrow> kc (zz ysg)"
    and jp: "cJP Xjp \<Longrightarrow> kc (jz Xjp)"
    and jq: "cJQ Xjq \<Longrightarrow> kc (jz Xjq)"
    and ja: "cJA Xja \<Longrightarrow> cJP Xja \<Longrightarrow> kc (jy Xja)"
    and jb: "cJA Xjb \<Longrightarrow> cJQ Xjb \<Longrightarrow> kc (jy Xjb)"
    and jlt: "cJP Xjl \<Longrightarrow> kc (jn Xjl)"
    and jge: "\<not> cJP Xjg \<Longrightarrow> kc (jn Xjg)"
    and jwr: "(\<And>i. i < njw \<Longrightarrow> kc (jz (Ejw i))) \<Longrightarrow> kc (jw njw Ejw)"
    and hn_kc: "(\<And>x. cU x \<Longrightarrow> cV ihn x) \<Longrightarrow> kc (hn ihn)"
    and c15: "(a15 = b15 \<Longrightarrow> Q17 (f17 (a15 + 0))) \<Longrightarrow> kc (h15 a15 b15)"
    and r15: "(a15r = b15r \<Longrightarrow> kc (g15 a15r)) \<Longrightarrow> kc (m15 a15r b15r)"
    and e15: "Q17 (f17 (ae15 + 0)) \<Longrightarrow> kc (g15 ae15)"
    and t15: "kc (m15 A15 B15) \<Longrightarrow> kc (h15 A15 B15) \<Longrightarrow> kc (top15 A15 B15)"

declare r5 [concept_intro] and f5 [concept_intro]
declare r8 [concept_intro] and f8 [concept_intro] and sqp [concept_intro]
declare ri [concept_intro] and fi [concept_intro]
declare r11 [concept_intro!] and r12 [concept_intro!] and p11 [concept_intro!]
declare p13a [concept_intro!] and p13b [concept_intro!]
declare rgen [concept_intro] and g7 [concept_intro] and h7 [concept_intro]
declare cw_kc [concept_intro] and iv_kc [concept_intro] and jv_kc [concept_intro]
declare rq_kc [concept_intro]
declare r17 [concept_intro] and r17b [concept_intro] and e17 [concept_intro]
declare pw [concept_intro] and rs [concept_intro!] and pc [concept_intro] and sg [concept_intro]
declare jp [concept_intro] and jq [concept_intro] and ja [concept_intro] and jb [concept_intro]
declare jlt [concept_intro] and jge [concept_intro] and jwr [concept_intro]
declare hn_kc [concept_intro]
declare c15 [concept_intro] and r15 [concept_intro] and e15 [concept_intro] and t15 [concept_intro]

text \<open>T11, a variable of functions: the hypothesis of r11f comes back, by r11g and r11h, at the
  same variable, which is applied to the bound one there.  In r11c to r11e the variable stands
  alone.\<close>

axiomatization f11 c11 :: "'a kc"
    and g11 h11 :: "(nat \<Rightarrow> bool) \<Rightarrow> 'a kc"
    and d11 e11 :: "nat set \<Rightarrow> 'a kc"
  where r11f: "((\<forall>z. Vf z \<longrightarrow> cQ z) \<Longrightarrow> kc (g11 Vf)) \<Longrightarrow> kc f11"
    and r11g: "((\<forall>z. Vg z \<longrightarrow> cQ z) \<Longrightarrow> kc (h11 Vg)) \<Longrightarrow> kc (g11 Vg)"
    and r11h: "((\<forall>z. Vh z \<longrightarrow> cQ z) \<Longrightarrow> kc (g11 Vh)) \<Longrightarrow> kc (h11 Vh)"
    and r11c: "(Vc \<subseteq> Ai \<Longrightarrow> kc (d11 Vc)) \<Longrightarrow> kc c11"
    and r11d: "(Vd \<subseteq> Ai \<Longrightarrow> kc (e11 Vd)) \<Longrightarrow> kc (d11 Vd)"
    and r11e: "(Ve \<subseteq> Ai \<Longrightarrow> kc (d11 Ve)) \<Longrightarrow> kc (e11 Ve)"

declare r11f [concept_intro] and r11g [concept_intro] and r11h [concept_intro]
declare r11c [concept_intro] and r11d [concept_intro] and r11e [concept_intro]

text \<open>S3, a variable of functions: the hypothesis of xo1_r is that of xo_r at another variable.\<close>

axiomatization xo :: "'a kc" and xo1 xo2 :: "(nat \<Rightarrow> nat) \<Rightarrow> 'a kc"
  where xo_r: "((\<forall>z. cQ (V z)) \<Longrightarrow> kc (xo1 V)) \<Longrightarrow> kc xo"
    and xo1_r: "((\<forall>z. cQ (W z)) \<Longrightarrow> kc (xo2 W)) \<Longrightarrow> kc (xo1 V)"
    and xo2_r: "(\<forall>z. cQ (W z)) \<Longrightarrow> kc (xo2 W)"

declare xo_r [concept_intro] and xo1_r [concept_intro] and xo2_r [concept_intro]

text \<open>More hypotheses that come back at a variable that a rule leaves.  In the constants with x
  the variable is applied to a bound one, in those with y it stands alone, and both have the
  same results.

  x16 and y16: two rules lead from kc (xm16 V) back to it, each under a hypothesis of its own,
  and the proof is by c16, 16 steps away.  Where each round adds its hypothesis again, the
  search meets the limit on goals before that proof.

  x1tw and y1tw: finite (rtw (qtw 0)) follows from finite Ai and the hypothesis only where one
  half of the conjunction rewrites the other.  The simplifier does that between two premises,
  not inside one: it would need the hypothesis twice.  In x2tw and y2tw the halves are two
  hypotheses.\<close>

axiomatization x16 y16 c16 :: "nat \<Rightarrow> 'a kc"
    and xm16 :: "(nat \<Rightarrow> nat) \<Rightarrow> 'a kc" and ym16 :: "nat \<Rightarrow> 'a kc"
  where x16_m: "kc (xm16 V) \<Longrightarrow> kc (x16 n)" and x16_c: "kc (c16 n) \<Longrightarrow> kc (x16 n)"
    and y16_m: "kc (ym16 v) \<Longrightarrow> kc (y16 n)" and y16_c: "kc (c16 n) \<Longrightarrow> kc (y16 n)"
    and c16_S: "kc (c16 n) \<Longrightarrow> kc (c16 (Suc n))" and c16_0: "kc (c16 0)"
    and xm16_P: "((\<forall>z. cP (V z)) \<Longrightarrow> kc (xm16 V)) \<Longrightarrow> kc (xm16 V)"
    and xm16_Q: "((\<forall>z. cQ (V z)) \<Longrightarrow> kc (xm16 V)) \<Longrightarrow> kc (xm16 V)"
    and ym16_P: "(cP v \<Longrightarrow> kc (ym16 v)) \<Longrightarrow> kc (ym16 v)"
    and ym16_Q: "(cQ v \<Longrightarrow> kc (ym16 v)) \<Longrightarrow> kc (ym16 v)"

declare x16_m [concept_intro] and x16_c [concept_intro] and y16_m [concept_intro]
declare y16_c [concept_intro] and c16_S [concept_intro] and c16_0 [concept_intro]
declare xm16_P [concept_intro] and xm16_Q [concept_intro]
declare ym16_P [concept_intro] and ym16_Q [concept_intro]

axiomatization ptw qtw :: "nat \<Rightarrow> nat set" and rtw :: "nat set \<Rightarrow> nat set"
    and x1tw y1tw x2tw y2tw etw :: "'a kc"
    and xm1tw xm2tw :: "(nat \<Rightarrow> nat) \<Rightarrow> 'a kc" and ym1tw ym2tw :: "nat \<Rightarrow> 'a kc"
  where x1tw_r:
      "((\<forall>z. ptw (V z) = qtw z) \<and> (\<forall>z. rtw (ptw (V z)) = Ai) \<Longrightarrow> kc (xm1tw V)) \<Longrightarrow> kc x1tw"
    and xm1tw_r:
      "((\<forall>z. ptw (V z) = qtw z) \<and> (\<forall>z. rtw (ptw (V z)) = Ai) \<Longrightarrow> kc etw) \<Longrightarrow> kc (xm1tw V)"
    and y1tw_r: "(ptw v = qtw 0 \<and> rtw (ptw v) = Ai \<Longrightarrow> kc (ym1tw v)) \<Longrightarrow> kc y1tw"
    and ym1tw_r: "(ptw v = qtw 0 \<and> rtw (ptw v) = Ai \<Longrightarrow> kc etw) \<Longrightarrow> kc (ym1tw v)"
    and x2tw_r:
      "(\<lbrakk>\<forall>z. ptw (V z) = qtw z; \<forall>z. rtw (ptw (V z)) = Ai\<rbrakk> \<Longrightarrow> kc (xm2tw V)) \<Longrightarrow> kc x2tw"
    and xm2tw_r:
      "(\<lbrakk>\<forall>z. ptw (V z) = qtw z; \<forall>z. rtw (ptw (V z)) = Ai\<rbrakk> \<Longrightarrow> kc etw) \<Longrightarrow> kc (xm2tw V)"
    and y2tw_r: "(\<lbrakk>ptw v = qtw 0; rtw (ptw v) = Ai\<rbrakk> \<Longrightarrow> kc (ym2tw v)) \<Longrightarrow> kc y2tw"
    and ym2tw_r: "(\<lbrakk>ptw v = qtw 0; rtw (ptw v) = Ai\<rbrakk> \<Longrightarrow> kc etw) \<Longrightarrow> kc (ym2tw v)"
    and etw_r: "finite (rtw (qtw 0)) \<Longrightarrow> kc etw"

declare x1tw_r [concept_intro] and xm1tw_r [concept_intro]
declare y1tw_r [concept_intro] and ym1tw_r [concept_intro]
declare x2tw_r [concept_intro] and xm2tw_r [concept_intro]
declare y2tw_r [concept_intro] and ym2tw_r [concept_intro] and etw_r [concept_intro]

text \<open>On grp of Search_Test.  T5: sharing across different hypotheses would be wrong, the
  hypothesis first and second.  T6: twin3 and twin4, the two orders of two premises under
  different hypotheses.  T10d: a hypothesis of one premise is not used under another premise of
  the same rule.  T10: nested wrappers through the rules of gprod of Search_Test.  M5: grp (pg G)
  is solved under the hypothesis cK G by pg_grp, whose condition that hypothesis closes; the
  condition cL G of qg_grp then meets the simp rule cL_pg, whose condition grp (pg G) a search
  inside the closing is asked for, without the hypothesis.  cL_pg is a simp rule of the context
  of that case only.\<close>

axiomatization cA :: bool and cB :: bool
    and w :: "'a grp \<Rightarrow> 'a grp"
    and w2 :: "'a grp \<Rightarrow> 'a grp"
    and pairw :: "'a grp \<Rightarrow> 'a grp"
    and pairv :: "'a grp \<Rightarrow> 'a grp"
    and spl :: "'a grp \<Rightarrow> 'a grp"
    and twin3 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and twin4 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and vw :: "'a grp \<Rightarrow> 'a grp"
    and ppg :: "'a grp \<Rightarrow> 'a grp"
    and uu :: "'a grp \<Rightarrow> 'a grp"
    and svg :: "'a grp \<Rightarrow> 'a grp"
    and I0 :: "nat set" and J0 :: "nat set"
    and E0 :: "nat \<Rightarrow> nat \<Rightarrow> 'a grp"
    and cK :: "'a grp \<Rightarrow> bool"
    and cL :: "'a grp \<Rightarrow> bool"
    and pg :: "'a grp \<Rightarrow> 'a grp"
    and qg :: "'a grp \<Rightarrow> 'a grp"
    and tg :: "'a grp \<Rightarrow> 'a grp"
  where w_grp: "cA \<Longrightarrow> grp (w G)"
    and vw_grp: "grp (w G) \<Longrightarrow> grp (vw G)"
    and ppg_grp: "(cA \<Longrightarrow> grp (vw G)) \<Longrightarrow> grp (vw G) \<Longrightarrow> grp (ppg G)"
    and uu_grp: "grp G \<Longrightarrow> grp (uu G)"
    and svg_grp: "(cA \<Longrightarrow> grp (uu G)) \<Longrightarrow> grp (uu G) \<Longrightarrow> grp (svg G)"
    and w2_grp: "cA \<Longrightarrow> grp (w2 G)"
    and pairw_grp: "(cA \<Longrightarrow> grp (w G)) \<Longrightarrow> grp (w G) \<Longrightarrow> grp (pairw G)"
    and pairv_grp: "grp (w G) \<Longrightarrow> (cA \<Longrightarrow> grp (w G)) \<Longrightarrow> grp (pairv G)"
    and spl_grp: "(cA \<Longrightarrow> grp (w G)) \<Longrightarrow> (cB \<Longrightarrow> grp (w2 G)) \<Longrightarrow> grp (spl G)"
    and twin3_grp:
      "(cyclic H \<Longrightarrow> grp (sub G H)) \<Longrightarrow> (central G H \<Longrightarrow> grp (sub G H)) \<Longrightarrow> grp (twin3 G H)"
    and twin4_grp:
      "(central G H \<Longrightarrow> grp (sub G H)) \<Longrightarrow> (cyclic H \<Longrightarrow> grp (sub G H)) \<Longrightarrow> grp (twin4 G H)"
    and eE: "i \<in> I0 \<Longrightarrow> j \<in> J0 \<Longrightarrow> grp (E0 i j)"
    and tg_grp: "(cK G \<Longrightarrow> grp (pg G)) \<Longrightarrow> grp (qg G) \<Longrightarrow> grp (tg G)"
    and pg_grp: "cK G \<Longrightarrow> grp (pg G)"
    and qg_grp: "cL G \<Longrightarrow> grp (qg G)"
    and cL_pg: "grp (pg G) \<Longrightarrow> cL G"

declare w_grp [concept_intro] and w2_grp [concept_intro]
declare pairw_grp [concept_intro] and pairv_grp [concept_intro] and spl_grp [concept_intro]
declare vw_grp [concept_intro] and ppg_grp [concept_intro]
declare uu_grp [concept_intro] and svg_grp [concept_intro]
declare twin3_grp [concept_intro] and twin4_grp [concept_intro] and eE [concept_intro]
declare tg_grp [concept_intro] and pg_grp [concept_intro] and qg_grp [concept_intro]

text \<open>On grp of Search_Test, for simp with the solver concept_fact: tq_grp leaves the condition
  cR G, which cR_grp, a simp rule of the context of that case only, rewrites to True where
  grp G is proved.\<close>

axiomatization tq :: "'a grp \<Rightarrow> 'a grp"
    and cR :: "'a grp \<Rightarrow> bool"
  where tq_grp: "cR G \<Longrightarrow> grp (tq G)"
    and cR_grp: "grp G \<Longrightarrow> cR G"

declare tq_grp [concept_intro]

text \<open>A procedure for the selector Simpset, added in the cases that say so: it proves its
  equation vn K = 0 by Goal.prove in the context that the simplifier hands over, and the
  condition kc K by concept_fact.  kn_kc is a fact about kn 0 alone; kn_vn is the lemma of the
  case of covering, and the rule of the case of concept_intro.\<close>

axiomatization vn :: "'a kc \<Rightarrow> nat"
    and kn :: "nat \<Rightarrow> 'a kc"
  where vn_eq: "kc K \<Longrightarrow> vn K = 0"
    and kn_kc: "kc (kn 0)"

declare kn_kc [concept_intro]

lemma kn_vn: "kc K \<Longrightarrow> kc (kn (vn K))"
  by (simp add: vn_eq kn_kc)

simproc_setup passive vn_value ("vn K") = \<open>
  K (fn ctxt => fn ct =>
    let
      val eq = HOLogic.mk_Trueprop (HOLogic.mk_eq (Thm.term_of ct, \<^term>\<open>0 :: nat\<close>));
      val args =
        {instantiate = false, conditions = false, max_distance = NONE, warn_goal_limit = false};
      val th =
        Goal.prove ctxt [] [] eq (fn {context, ...} =>
          HEADGOAL
            (resolve_tac context @{thms vn_eq} THEN' Concept_Fact.concept_fact_tac args context));
    in SOME (th RS eq_reflection) end)\<close>

ML \<open>
structure HT =
struct

structure I = Concept_Reasoner;


(** the output **)

val out_path =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "hypotheses_test.out");

val lines = Unsynchronized.ref ([]: string list);

(*the file is written again after every line: a later failure loses nothing*)
fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

(*a case that must not stop the theory: its error is written instead*)
fun guarded label f =
  \<^try>\<open>f () catch exn => out (label ^ ": ERROR " ^ Runtime.exn_message exn)\<close>;


(** the cases **)

(*found: whether a derivation was found, or the tactic gave a state; conditions: those for the
  user, or the subgoals that the tactic left; keys, goals: of the search, ~1 where not counted;
  theorem: what prove made of the derivation, or the state; hyps_ok: its hypotheses are among
  the assumptions of the context and the premises of the simplifier there; hhf: its premises
  are in HHF normal form*)
type seen =
 {found: bool, conditions: string list, keys: int, goals: int, theorem: string, hyps_ok: bool,
  hhf: bool};

val results = Unsynchronized.ref ([]: (string * seen) list);

(*the closing on: the ready-made simplifier within 400 steps*)
val closing_on = Concept_Search.simplifier (SOME 400);

fun hyps_ok ctxt th =
  subset (op aconv)
    (Thm.hyps_of th,
     map Thm.term_of (Assumption.all_assms_of ctxt) @ map Thm.prop_of (Simplifier.prems_of ctxt));

val hhf = forall (Drule.is_norm_hhf {protect = false}) o Thm.prems_of;

fun record label (seen: seen) =
  (out ("  keys: " ^ string_of_int (#keys seen) ^ "; theorem: " ^ #theorem seen ^
     (if #hyps_ok seen then "" else "; HYPOTHESES OUTSIDE THE CONTEXT"));
   Unsynchronized.change results (cons (label, seen)));

(*a search for the goal s with the closing, with conditions or without; a derivation found is
  proved*)
fun search_case label {closing, unconditional} ctxt s =
  guarded label (fn () =>
    let
      val goal = S.goal ctxt s;
      fun search () =
        if unconditional then
          (case Concept_Search.search_unconditional closing ctxt goal of
            SOME d => (I.Found {value = d, cut_short = false}, {keys = ~1, goals = ~1, way = []})
          | NONE => (I.Failed I.No_Plan, {keys = ~1, goals = ~1, way = []}))
        else
          Concept_Search.search_with_counts {max_distance = NONE, closing = closing} ctxt goal;
      val (r, {keys, goals, ...}) = Timeout.apply (Time.fromSeconds 300) search ();
      val _ = out (label ^ ": " ^ S.result ctxt r);
      val seen =
        (case r of
          I.Found {value, ...} =>
            let val th = Concept_Search.prove ctxt value in
              {found = true,
               conditions = map (S.show ctxt) (#conditions (Concept_Search.tidy ctxt value)),
               keys = keys, goals = goals, theorem = S.show ctxt (Thm.prop_of th),
               hyps_ok = hyps_ok ctxt th, hhf = hhf th}
            end
        | I.Failed _ =>
            {found = false, conditions = [], keys = keys, goals = goals, theorem = "",
             hyps_ok = true, hhf = true});
    in record label seen end);

(*the proof method on the goal s: the subgoals that it leaves*)
fun method_case label ctxt s =
  guarded label (fn () =>
    let
      val st = Goal.init (Thm.cterm_of ctxt (S.goal ctxt s));
      val tac = Concept_Fact.concept_fact_tac
          {instantiate = false, conditions = true, max_distance = NONE, warn_goal_limit = false}
          ctxt 1;
      val result = Timeout.apply (Time.fromSeconds 300) (Seq.pull o tac) st;
      val seen =
        (case result of
          SOME (st', _) =>
            {found = true, conditions = map (S.show ctxt) (Thm.prems_of st'), keys = ~1, goals = ~1,
             theorem = S.show ctxt (Thm.prop_of st'), hyps_ok = hyps_ok ctxt st', hhf = hhf st'}
        | NONE =>
            {found = false, conditions = [], keys = ~1, goals = ~1, theorem = "", hyps_ok = true,
             hhf = true});
      val _ =
        out (label ^ ": " ^
          (if #found seen then "subgoals [" ^ commas (#conditions seen) ^ "]" else "no result"));
    in record label seen end);

(*the attribute on the proposition s: the premises of its theorem*)
fun attribute_case label ctxt s =
  guarded label (fn () =>
    let
      val th = Concept_Fact.prove_proposition ctxt (s, Position.none);
      val seen =
        {found = true, conditions = map (S.show ctxt) (Thm.prems_of th), keys = ~1, goals = ~1,
         theorem = S.show ctxt (Thm.prop_of th), hyps_ok = hyps_ok ctxt th, hhf = hhf th};
      val _ = out (label ^ ": premises [" ^ commas (#conditions seen) ^ "]");
    in record label seen end);

fun with_closing closing = {closing = closing, unconditional = false};

(*host_premise on the propositions host and conditions, read together: whether it proves the
  host*)
val hosts = Unsynchronized.ref ([]: (string * bool) list);
fun host_case label thy host conditions =
  guarded label (fn () =>
    let
      val ctxt = Proof_Context.init_global thy;
      val (host' :: conditions') = Syntax.read_props ctxt (host :: conditions);
      val result = Concept_Fact.host_premise thy {host = host', conditions = conditions'};
    in
      out (label ^ ": " ^
        (case result of
          SOME th => "proved: " ^ S.show ctxt (Thm.prop_of th)
        | NONE => "not proved"));
      Unsynchronized.change hosts (cons (label, is_some result))
    end);

(*covering of a lemma: the rules that cover it, or that none do*)
val coverings = Unsynchronized.ref ([]: (string * string) list);
fun covering_case label ctxt th =
  guarded label (fn () =>
    let
      val covered =
        (case Concept_Fact.covering ctxt th of
          Concept_Fact.Not_Covered => "not covered"
        | Concept_Fact.No_Rule => "no rule"
        | Concept_Fact.By_Rules rules =>
            "by " ^ commas (map (S.show ctxt o Thm.prop_of o #thm) rules));
    in out (label ^ ": " ^ covered); Unsynchronized.change coverings (cons (label, covered)) end);

(*th declared concept_intro in thy: the rules that the table then has under the key of the
  goal s*)
val declarations = Unsynchronized.ref ([]: (string * string list) list);
fun declaration_case label thy th s =
  guarded label (fn () =>
    let
      val atts = map (Attrib.attribute_global thy) @{attributes [concept_intro]};
      val ctxt = Proof_Context.init_global (#2 (Thm.theory_attributes atts th thy));
      val rules = map (S.show ctxt o Thm.prop_of o #rule) (I.entries_for ctxt (S.goal ctxt s));
    in
      out (label ^ ": the rules " ^ commas rules);
      Unsynchronized.change declarations (cons (label, rules))
    end);

(*a stand-in for the solver concept_fact on grp (pg G), a procedure added to the simpset of the context
  of a case: a search without conditions in the context that the simplifier hands over, and
  what it found as a theorem of grp (pg G) == True.  Each of its searches is noted, the latest
  first: the derivation that it found, or none*)
val pg_outcomes = Unsynchronized.ref ([]: string list);
fun pg_fact ctxt =
  Simplifier.add_proc
    (Simplifier.make_simproc ctxt
      {name = "pg_fact", kind = Simplifier.Simproc,
       lhss = [Syntax.read_term ctxt "grp (pg (G :: 'a grp))"],
       proc = fn _ => fn ctxt' => fn ct =>
        (case
          Concept_Search.search_unconditional closing_on ctxt'
            (HOLogic.mk_Trueprop (Thm.term_of ct))
         of
          SOME found =>
           (Unsynchronized.change pg_outcomes (cons (S.derivation ctxt' (#derivation found)));
            SOME (Concept_Search.prove ctxt' found RS @{thm Eq_TrueI}))
        | NONE => (Unsynchronized.change pg_outcomes (cons "none"); NONE)),
       identifier = []})
    ctxt;

(*what a search for the goal s traces of its closings with concept_fact_trace; the tracing hook
  is one for all threads, so that of the others is passed on*)
val traces = Unsynchronized.ref ([]: (string * string) list);
fun trace_case label ctxt s =
  guarded label (fn () =>
    let
      val messages =
        S.traced (fn () =>
          ignore (Concept_Search.search {max_distance = NONE, closing = closing_on}
            (Config.put Concept_Type.trace true ctxt) (S.goal ctxt s)));
      val text = space_implode " ;; " (filter (String.isPrefix "a condition was closed") messages);
    in out (label ^ ": " ^ text); Unsynchronized.change traces (cons (label, text)) end);

(*T7 taken apart: the subgoal of the condition cP x where x = y and cP y are the premises in
  force at the entrance of the search (with_premises), as the method makes them; what the run of
  the closing gives on it; asm_full_simp_tac on it where its premises are also among those of
  the simplifier without their rules, the state that Simplifier.add_prems made before, and where
  they are not.  Predicted: the subgoal \<lbrakk>x = y; cP y\<rbrakk> \<Longrightarrow> cP x; the run closes it;
  asm_full_simp_tac leaves cP y \<Longrightarrow> cP x in the first context (the arithmetic simproc
  fast_arith_nat proves the premise x = y from its copy, so it becomes no rewrite rule) and
  closes it in the second*)
fun t7_diagnostic ctxt =
  guarded "T7, diagnostic" (fn () =>
    let
      val read = S.goal ctxt;
      val prems = map (Thm.assume o Thm.cterm_of ctxt o read) ["x = (y::nat)", "cP y"];
      val (subgoal, outcome) =
        Concept_Search.closing_run_for_tests closing_on (Concept_Search.with_premises prems ctxt)
          (read "cP x");
      val outcome_text =
        (case outcome of
          NONE => "the bound was reached"
        | SOME NONE => "open"
        | SOME (SOME th) => "closed: " ^ S.show ctxt (Thm.prop_of th));
      val st0 = Goal.init (Thm.cterm_of ctxt subgoal);
      fun asm_full ctxt' =
        (case SINGLE (Simplifier.asm_full_simp_tac ctxt' 1) st0 of
          SOME st =>
            if Thm.no_prems st then "closed"
            else "left [" ^ commas (map (S.show ctxt) (Thm.prems_of st)) ^ "]"
        | NONE => "no result");
    in
      out ("T7, diagnostic: the subgoal " ^ S.show ctxt subgoal);
      out ("  the run of the closing on it: " ^ outcome_text);
      out ("  asm_full_simp_tac, its premises also among those of the simplifier: " ^
        asm_full (Simplifier.add_prems prems ctxt));
      out ("  asm_full_simp_tac, its premises not among them: " ^ asm_full ctxt)
    end);

(*tac on the goal s with the solver concept_fact switched on: whether its first state has no
  subgoal; then the same with the solver switched off.  tac: asm_full_simp_tac, as the method
  simp, or simp_tac, as simp (no_asm), which hands the solver the conclusion as written*)
val simps = Unsynchronized.ref ([]: (string * (string * string)) list);
fun simp_case label tac ctxt s =
  guarded label (fn () =>
    let
      fun closed solver =
        let
          val ctxt' = Config.put Concept_Fact.solver_in_simp solver ctxt;
          val st0 = Goal.init (Thm.cterm_of ctxt' (S.goal ctxt' s));
        in
          (case Timeout.apply (Time.fromSeconds 300) (Seq.pull o tac ctxt' 1) st0 of
            SOME (st, _) => if Thm.no_prems st then "closed" else "open"
          | NONE => "no result")
        end;
      val (on, off) = (closed true, closed false);
    in
      out (label ^ ": " ^ on ^ "; without the solver concept_fact: " ^ off);
      Unsynchronized.change simps (cons (label, (on, off)))
    end);

fun run_all ctxt =
  let
    val on = with_closing closing_on;
    val add_vn_value =
      Concept_Type.map_selector_simpset (Simplifier.add_proc \<^simproc>\<open>vn_value\<close>);
    val with_vn_value = Context.proof_map add_vn_value ctxt;
    val thy_with_vn_value = Context.theory_map add_vn_value (Proof_Context.theory_of ctxt);
    val fourteen = funpow 14 (fn s => "(Suc " ^ s ^ ")") "0";
  in
    (*T9: the goal kc (F5 i) stands under i < n5, which closes the condition of f5: found,
      conditions [], also without conditions and with lookup only.  Without a closing, as before
      this design: the condition \<And>i. i < n5 \<Longrightarrow> i < n5 is left*)
    search_case "T9" on ctxt "kc (mk5 n5 F5)";
    search_case "T9, without conditions" {closing = closing_on, unconditional = true} ctxt
      "kc (mk5 n5 F5)";
    search_case "T13, lookup only" (with_closing Concept_Search.lookup_only) ctxt
      "kc (mk5 n5 F5)";
    search_case "T9, no closing" (with_closing Concept_Search.no_closing) ctxt "kc (mk5 n5 F5)";
    (*T2: the fact h in hand, an entry by assumption destruction: no subgoal.  T2b: the same as a
      premise of the goal, an entry by destruction and a premise of every subgoal: no subgoal*)
    method_case "T2, a fact in hand" ctxt "kc (mk5 n F)";
    method_case "T2b, a premise of the goal" ctxt
      "(\<And>i. i < m \<Longrightarrow> kc (E i)) \<Longrightarrow> kc (mk5 m E)";
    (*T3: twin_grp without a closing, as in Search_Test.  T4: with the closing on, sub_central
      closes central G H under it, and the goal of the second premise is served by that of the
      first, which leaves nothing: conditions [], two keys (the top goal, grp (sub G H) under
      central G H; grp G, which g gives, is discharged at the match); three or more where it is
      not served.  T4b: twin2_grp, whose
      second premise gives grp (sub G H) under central G H again, the key of the first:
      conditions [central G H \<Longrightarrow> cyclic H]*)
    search_case "T3" (with_closing Concept_Search.no_closing) ctxt "grp (twin G H)";
    search_case "T4" on ctxt "grp (twin G H)";
    search_case "T4b" on ctxt "grp (twin2 G H)";
    (*T5: grp (w G) under cA closes cA; grp (w G) without it leaves cA; in both orders the result
      is conditions [cA], and the theorem cA \<Longrightarrow> grp (pairw G), without a hypothesis*)
    search_case "T5, the hypothesis first" on ctxt "grp (pairw G)";
    search_case "T5, the hypothesis second" on ctxt "grp (pairv G)";
    (*T6: in both orders conditions
      [cyclic H \<Longrightarrow> H \<subseteq> mon.carrier (grp.mon (center G))]: under central (center G) H the
      goal is solved by sub_central, under cyclic H only sub_grp leaves the least.  The goal
      grp (center G) of either rule is solved by center_comm without a hypothesis (its
      premise grp G, which g gives, is discharged at the match), so it is served across the
      two hypotheses: 4 keys.  On twin3 G H itself grp G would be no goal*)
    search_case "T6, cyclic first" on ctxt "grp (twin3 (center G) H)";
    search_case "T6, central first" on ctxt "grp (twin4 (center G) H)";
    (*T10d: cA is in force under the first premise only: conditions [cB \<Longrightarrow> cA]*)
    search_case "T10d" on ctxt "grp (spl G)";
    (*T10b: j < n8 under i < n8 and j < i, by arithmetic; 0 < n9 under i < n9, by arithmetic:
      both conditions []*)
    search_case "T10b, two hypotheses" on ctxt "kc (mk8 n8 F8)";
    search_case "T10b, a parameter that the goal lacks" on ctxt "kc (mk5 n9 (\<lambda>i. sq n9))";
    (*T10: the goal grp (E0 i ia) stands under i \<in> I0 and ia \<in> J0, from two wrappers, or from
      one wrapper with two hypotheses; the conditions of eE need the outer and the inner one:
      found, conditions [], in all three*)
    search_case "T10, two wrappers" on ctxt "grp (gprod I0 (\<lambda>i. gprod J0 (\<lambda>j. E0 i j)))";
    search_case "T10, gprod2" on ctxt "grp (gprod2 I0 J0 E0)";
    search_case "T10, gprod3" on ctxt "grp (gprod3 I0 J0 E0)";
    (*T10c: rs gives kc (gk i) under cQ k and cQ i, where the condition cQ i of pc closes; a
      condensation that instantiated the parameter i of the form would take cQ i for a copy of
      cQ k and leave \<And>i. cQ k \<Longrightarrow> cQ i.  No subgoal*)
    method_case "T10c" ctxt "cQ k \<Longrightarrow> kc (allg gk)";
    (*T12b: the condition 0 \<le> ?k, whose variable a rule leaves, holds for every value: conditions
      [] (before this design 0 \<le> ?k was left)*)
    search_case "T12b" on ctxt "kc (zz y)";
    (*i \<in> Ai under i \<in> Ai \<inter> Bi: the simplifier splits the hypothesis, conditions [];
      the lookup alone does not: conditions [\<And>i. i \<in> Ai \<inter> Bi \<Longrightarrow> i \<in> Ai]*)
    search_case "an intersection, the simplifier" on ctxt "kc (mki Ai Bi Fi)";
    search_case "an intersection, lookup only" (with_closing Concept_Search.lookup_only) ctxt
      "kc (mki Ai Bi Fi)";
    (*T11: no plan, at once; 4 keys with one pair, 9 with two (before this design 2 and 3)*)
    search_case "T11, one pair" on ctxt "kc (s11 y)";
    search_case "T11, two pairs" on ctxt "kc (s13 y)";
    (*T11, a variable of functions, or one that stands alone: no plan, at once; the fourth goal is
      the second one, its hypothesis a copy: 3 keys, 4 goals*)
    search_case "T11, a variable of functions" on ctxt "kc f11";
    search_case "T11, a variable that stands alone" on ctxt "kc c11";
    (*T11 with two rules and another proof, 16 steps away: found, conditions [], 20 keys,
      26 goals*)
    search_case "T11, another proof, a variable of functions" on ctxt
      ("kc (x16 " ^ fourteen ^ ")");
    search_case "T11, another proof, a variable that stands alone" on ctxt
      ("kc (y16 " ^ fourteen ^ ")");
    (*A copy adds no hypothesis for the closing either: the simplifier has the conjunction once,
      and the condition is left, shown under both premises; simp leaves the goal.  With the
      halves as two hypotheses the condition is closed: no subgoal, and simp proves the goal*)
    List.app (fn (label, s) =>
        (method_case label ctxt ("finite Ai \<Longrightarrow> " ^ s);
         simp_case (label ^ ", by simp") Simplifier.asm_full_simp_tac ctxt ("finite Ai \<Longrightarrow> " ^ s)))
      [("needed twice, a variable of functions", "kc x1tw"),
       ("needed twice, a variable that stands alone", "kc y1tw"),
       ("two hypotheses, a variable of functions", "kc x2tw"),
       ("two hypotheses, a variable that stands alone", "kc y2tw")];
    (*T12: the hypothesis i < ?m keeps its variable; 0 \<le> i is closed for every value: found,
      conditions [], the theorem proved.  i < 5 is not: conditions [\<And>i. i < ?m \<Longrightarrow> i < 5], the
      variable not instantiated*)
    search_case "T12, closed" on ctxt "kc (mk7 G7)";
    search_case "T12, left" on ctxt "kc (mk7 H7)";
    (*T7: a premise of the goal rewrites the condition, the other closes it: no subgoal in both
      orientations.  T8: the solver for orders and arithmetic on premises of the goal: no
      subgoal.  A literal premise: closed at the step by the method and by the attribute,
      whose theorem keeps the premise of the proposition only*)
    method_case "T7, x = y" ctxt "x = y \<Longrightarrow> cP y \<Longrightarrow> kc (cw x)";
    method_case "T7, y = x" ctxt "y = x \<Longrightarrow> cP y \<Longrightarrow> kc (cw x)";
    t7_diagnostic ctxt;
    method_case "T8, orders" ctxt "(u::'d::order) \<le> v \<Longrightarrow> v \<le> z \<Longrightarrow> kc (iv u z)";
    method_case "T8, nat" ctxt "(i::nat) < k \<Longrightarrow> kc (jv i k)";
    method_case "a literal premise, the method" ctxt "x \<in> A \<Longrightarrow> kc (rq x A)";
    attribute_case "a literal premise, the attribute" ctxt "x \<in> A \<Longrightarrow> kc (rq x A)";
    (*T17: under a = b the condition Q17 (f17 (a + 0)) becomes Q17 (f17 b); the fact q in hand
      is Q17 (f17 a), which the lookup at the end does not find in that form: left, conditions
      [\<And>x. a = b \<Longrightarrow> Q17 (f17 (a + 0))].  No rule is made of a fact (the owner's decision of
      2026-12-03).  Without the hypothesis it is closed, conditions []: a + 0 becomes a, and the
      lookup at the end finds Q17 (f17 a).
      The former scheme, rewriting_and_lookup, rewrites the condition alone in the closing
      simpset of the call, with a = b a premise and no rewrite rule, and looks up what is left:
      it closes both, conditions []*)
    search_case "T17" on ctxt "kc (mk17 a b (g17 a))";
    search_case "T17, without the equation" on ctxt "kc (mk17b a (g17 a))";
    search_case "T17, rewriting and lookup"
      (with_closing (Former_Scheme.rewriting_and_lookup NONE (SOME 400))) ctxt "kc (mk17 a b (g17 a))";
    search_case "T17, without the equation, rewriting and lookup"
      (with_closing (Former_Scheme.rewriting_and_lookup NONE (SOME 400))) ctxt "kc (mk17b a (g17 a))";
    (*A condition that joins solutions (concept B1's case).  jp and jq solve kc (jz x) and leave
      cJP x and cJQ x; neither is closed alone, and the search hands the user cJP x \<or> cJQ x.
      J1: nothing in force: conditions [cJP x \<or> cJQ x].  J2, J3: it is a premise of the goal:
      the joined condition is closed when the search has its result, so the method leaves no
      subgoal and the attribute no premise but that of its proposition.  J4: ja and jb share
      cJA x, which is taken out and left; the joined rest is closed.  J5: under a wrapper the
      joined condition is \<And>i. i < n9 \<Longrightarrow> cJP (je i) \<or> cJQ (je i): left; J5b: closed where
      that is a premise.  J6: jlt and jge leave cJP x and \<not> cJP x, whose disjunction the
      simplifier proves: conditions [], the theorem kc (jn x); without a closing it is left*)
    search_case "J1, a joined condition" on ctxt "kc (jz x)";
    method_case "J2, a joined condition that is a premise, the method" ctxt
      "cJP x \<or> cJQ x \<Longrightarrow> kc (jz x)";
    attribute_case "J3, a joined condition that is a premise, the attribute" ctxt
      "cJP x \<or> cJQ x \<Longrightarrow> kc (jz x)";
    method_case "J4, a shared condition" ctxt "cJP x \<or> cJQ x \<Longrightarrow> kc (jy x)";
    search_case "J5, a joined condition under a wrapper" on ctxt "kc (jw n9 je)";
    method_case "J5b, under a wrapper, a premise" ctxt
      "(\<And>i. i < m \<Longrightarrow> cJP (je i) \<or> cJQ (je i)) \<Longrightarrow> kc (jw m je)";
    search_case "J6, a joined condition that holds" on ctxt "kc (jn x)";
    search_case "J6, no closing" (with_closing Concept_Search.no_closing) ctxt "kc (jn x)";
    trace_case "J6, the trace" ctxt "kc (jn x)";
    (*What a solved goal serves.  S1: grp (vw G) under cA is solved without conditions, cA closed
      one goal further down, at grp (w G); its solution rests on cA, so grp (vw G) without cA is
      not served: conditions [cA], the theorem cA \<Longrightarrow> grp (ppg G) without a hypothesis.
      S2: grp (uu G) under cA is solved by uu_grp, whose premise grp G the fact g gives: it is
      discharged at the match, nothing closed; its solution rests on no hypothesis, so
      grp (uu G) without cA is served: conditions [], 2 keys (3 without the serving).  S3: the wrapper i < ?n is no copy of j < 5 in force: taking it for one would
      give the variable ?n of the goal a value; so 0 < ?n is closed under i < ?n: conditions []*)
    search_case "S1, a closing below a solved goal" on ctxt "grp (ppg G)";
    search_case "S2, a solution that rests on no hypothesis" on ctxt "grp (svg G)";
    search_case "S3, a wrapper that is no copy" on ctxt
      "kc (mk5 5 (\<lambda>j. mk5 ?n (\<lambda>i. sq ?n)))";
    (*S3, a variable of functions: \<forall>z. cQ (?W z) is no copy of \<forall>z. cQ (?V z) in force, so the
      condition of xo2_r is closed under it: conditions []*)
    search_case "S3, a variable of functions" on ctxt "kc xo";
    (*W4: the inner wrapper i < n5 has the shape of the outer one, j < n5, but its parameter is
      in the goal kc (F5 i): it is no copy, and the condition i < n5 of f5 is closed under it:
      conditions [].  (A copy may give a value only to a parameter that the goal lacks.)*)
    search_case "W4, a wrapper of the shape of one in force, its parameter in the goal" on ctxt
      "kc (mk5 n5 (\<lambda>j. mk5 n5 F5))";
    (*T7 with the equation after the fact: cP y is rewritten to cP x by the later premise y = x
      only where the premises are simplified by one another (asm_full_simp_tac): no subgoal*)
    method_case "T7, the equation after the fact" ctxt "cP y \<Longrightarrow> y = x \<Longrightarrow> kc (cw x)";
    (*The goals of T7 by simp, which the solver concept_fact closes; without it each stays
      open.  simp rewrites with the equation before its solvers run, so the solver gets the
      condition of cw_kc as a premise of its subgoal: closed.  With (no_asm) the solver gets
      kc (cw x) as written, and the closing at the step of cw_kc needs the rule of the
      equation to bring cP y and cP x together; its simplifier assumes the premises from the
      subgoal in the simpset that simp handed over and makes that rule, as the closing of the
      method does: closed.  (Where the premises of the solver were also premises of that
      simpset, x = y and the equation after the fact stayed open, as in the diagnostic above;
      y = x was closed: there the simplifier rewrites cP y, the premise before the equation in
      that subgoal, with its rule before fast_arith_nat proves the equation True)*)
    simp_case "T7, x = y, by simp" Simplifier.asm_full_simp_tac ctxt
      "x = y \<Longrightarrow> cP y \<Longrightarrow> kc (cw x)";
    simp_case "T7, x = y, by simp (no_asm)" Simplifier.simp_tac ctxt
      "x = y \<Longrightarrow> cP y \<Longrightarrow> kc (cw x)";
    simp_case "T7, y = x, by simp" Simplifier.asm_full_simp_tac ctxt
      "y = x \<Longrightarrow> cP y \<Longrightarrow> kc (cw x)";
    simp_case "T7, y = x, by simp (no_asm)" Simplifier.simp_tac ctxt
      "y = x \<Longrightarrow> cP y \<Longrightarrow> kc (cw x)";
    simp_case "T7, the equation after the fact, by simp" Simplifier.asm_full_simp_tac ctxt
      "cP y \<Longrightarrow> y = x \<Longrightarrow> kc (cw x)";
    simp_case "T7, the equation after the fact, by simp (no_asm)" Simplifier.simp_tac ctxt
      "cP y \<Longrightarrow> y = x \<Longrightarrow> kc (cw x)";
    (*The condition Q17 (f17 (u + 0)) of e17 has f17 u, which the goal lacks, so simp leaves
      the equation f17 u = z, on nat, to the closing, whose simplifier makes its rule there:
      the condition becomes Q17 z, a premise: closed.  (Where the equation was also a premise of
      the simpset of the closing, fast_arith_nat proved it True from that copy, it made no rule,
      and the condition stayed open)*)
    simp_case "an equation of a term that only the condition has, by simp"
      Simplifier.asm_full_simp_tac ctxt "Q17 z \<Longrightarrow> f17 u = z \<Longrightarrow> kc (g17 u v)";
    (*The closing of cR K at the step of tq_grp needs a concept fact from a premise: cR_grp
      rewrites cR K to True where grp K holds, which the solver concept_fact proves inside the
      closing along the parent edge from cgrp K, by what it reads of that premise there: the
      entries that the handler puts for it, whose mask holds once the simplifier of the
      closing has assumed it, and the premise in force: closed*)
    simp_case "a concept fact from a premise in a closing, by simp" Simplifier.asm_full_simp_tac
      (Simplifier.add_simp @{thm cR_grp} ctxt) "cgrp K \<Longrightarrow> grp (tq K)";
    (*The memo of closings, under the former scheme.  The condition of e15 under the hypothesis
      a = b of r15, and the condition a = b \<Longrightarrow> Q17 (f17 (a + 0)) of c15 under no hypothesis,
      have one subgoal; the former scheme takes a = b as a premise of the simplifier in the
      first (closed, by the fact q after a + 0 has become a) and as a rewrite rule in the second
      (a becomes b, nothing is looked up: left).  The memo keeps the two apart by the number
      of hypotheses in force: conditions [a = b \<Longrightarrow> Q17 (f17 (a + 0))]*)
    search_case "the memo, one subgoal under different numbers of hypotheses in force"
      (with_closing (Former_Scheme.rewriting_and_lookup NONE (SOME 400))) ctxt "kc (top15 a b)";
    (*host_premise hands its conditions over as premises in force: xh \<in> Ah closes the condition
      of rq_kc; proved*)
    host_case "a host premise under its conditions" (Proof_Context.theory_of ctxt)
      "kc (rq xh Ah)" ["xh \<in> Ah"];
    (*The procedure vn_value proves vn K = 0 by Goal.prove from the premise kc K of the call:
      the call declares the hypotheses of the premises that it assumes, without which Goal.prove
      fails ("Undeclared hyps").  The goal is proved by its selector-normalized form
      kc (kn 0): no subgoal, and the theorem of the attribute keeps the premise of the
      proposition only*)
    method_case "a procedure that proves from a premise of the call, the method" with_vn_value
      "kc K \<Longrightarrow> kc (kn (vn K))";
    attribute_case "a procedure that proves from a premise of the call, the attribute"
      with_vn_value "kc K \<Longrightarrow> kc (kn (vn K))";
    (*the same of a condition of a host and of a premise of a lemma, which host_premise and
      covering assume themselves: proved; covered by kn_kc*)
    host_case "a procedure that proves from a condition of a host" thy_with_vn_value
      "kc (kn (vn Kh))" ["kc Kh"];
    covering_case "a procedure that proves from a premise of a lemma" with_vn_value @{thm kn_vn};
    (*the same of a premise of a rule, held as true while its conclusion is brought into its
      selector-normalized form: the table has kn_vn with the conclusion kc (kn 0)*)
    declaration_case "a procedure that proves from a premise of a rule" thy_with_vn_value
      @{thm kn_vn} "kc (kn 0)";
    (*M5, the gate of the table of the call (solved in run).  grp (pg G) under cK G is solved
      without conditions, by pg_grp whose condition cK G that hypothesis closes; so it is not
      proved for the call.  The closing of cL G at the step of qg_grp then meets cL_pg, whose
      condition grp (pg G) the stand-in asks a search inside for, where cK G is not in force:
      that search derives it itself, its condition cK G stays open, and it finds nothing.
      Predicted: conditions [cL G], the theorem cL G \<Longrightarrow> grp (tg G) without a hypothesis; the
      search inside: none.  Without the gate the search inside takes the theorem of the outer
      goal (by proved in the call), whose hypothesis cK G then closes cL G: conditions [], and a
      theorem with the hypothesis cK G, which is outside the context*)
    pg_outcomes := [];
    search_case "M5, a goal solved under a hypothesis is not proved for the call" on
      (ctxt |> Simplifier.add_simp @{thm cL_pg} |> pg_fact) "grp (tg G)";
    out ("  the searches of the stand-in: " ^ commas (rev (! pg_outcomes)));
    (*A condition that is left comes back in HHF normal form, on the path of the proof method
      and on that of the attribute (norm_hhf in prove_subgoal).  hn_kc leaves
      \<And>x. cU x \<Longrightarrow> cV i x under the wrapper \<And>i. i < n9 of r5: as a proposition for the user
      that is \<And>i. i < n9 \<Longrightarrow> (\<And>x. cU x \<Longrightarrow> cV i x), which is not in HHF normal form.  Predicted:
      the one subgoal that the method leaves, and the one premise of the theorem of the
      attribute, is \<And>i x. \<lbrakk>i < n9; cU x\<rbrakk> \<Longrightarrow> cV i x, in HHF normal form.  Without norm_hhf
      on a path it is the form above*)
    method_case "a condition with a parameter of its own under a wrapper, the method" ctxt
      "kc (mk5 n9 hn)";
    attribute_case "a condition with a parameter of its own under a wrapper, the attribute" ctxt
      "kc (mk5 n9 hn)"
  end;

(*the checks; each fails the theory*)
fun check () =
  let
    fun seen label =
      (case AList.lookup (op =) (! results) label of
        SOME r => r
      | NONE => error ("Failed check: no result for " ^ label));
    fun expect name b = if b then () else error ("Failed check: " ^ name);
    fun found_with label conditions =
      let val r = seen label
      in expect label (#found r andalso #conditions r = conditions andalso #hyps_ok r) end;
    fun no_plan_with label keys =
      let val r = seen label in expect label (not (#found r) andalso #keys r = keys) end;
    fun theorem label s = expect (label ^ ", its theorem") (#theorem (seen label) = s);
  in
    found_with "T9" [];
    found_with "T9, without conditions" [];
    found_with "T13, lookup only" [];
    found_with "T9, no closing" ["\<And>i. i < n5 \<Longrightarrow> i < n5"];
    found_with "T2, a fact in hand" [];
    found_with "T2b, a premise of the goal" [];
    found_with "T3"
      ["central G H \<Longrightarrow> H \<subseteq> mon.carrier (grp.mon G)",
       "\<lbrakk>central G H; cyclic H\<rbrakk> \<Longrightarrow> H \<subseteq> mon.carrier (grp.mon G)"];
    found_with "T4" [];
    expect "T4, its second premise served" (#keys (seen "T4") = 2);
    found_with "T4b" ["central G H \<Longrightarrow> cyclic H"];
    found_with "T5, the hypothesis first" ["cA"];
    theorem "T5, the hypothesis first" "cA \<Longrightarrow> grp (pairw G)";
    found_with "T5, the hypothesis second" ["cA"];
    theorem "T5, the hypothesis second" "cA \<Longrightarrow> grp (pairv G)";
    found_with "T6, cyclic first" ["cyclic H \<Longrightarrow> H \<subseteq> mon.carrier (grp.mon (center G))"];
    found_with "T6, central first"
      ["cyclic H \<Longrightarrow> H \<subseteq> mon.carrier (grp.mon (center G))"];
    found_with "T10d" ["cB \<Longrightarrow> cA"];
    found_with "T10b, two hypotheses" [];
    found_with "T10b, a parameter that the goal lacks" [];
    found_with "T10, two wrappers" [];
    found_with "T10, gprod2" [];
    found_with "T10, gprod3" [];
    found_with "T10c" [];
    found_with "T12b" [];
    found_with "an intersection, the simplifier" [];
    found_with "an intersection, lookup only" ["\<And>i. i \<in> Ai \<inter> Bi \<Longrightarrow> i \<in> Ai"];
    no_plan_with "T11, one pair" 4;
    no_plan_with "T11, two pairs" 9;
    List.app (fn label =>
        (no_plan_with label 3; expect (label ^ ", its goals") (#goals (seen label) = 4)))
      ["T11, a variable of functions", "T11, a variable that stands alone"];
    List.app (fn label =>
        (found_with label [];
         expect (label ^ ", its counts")
          (#keys (seen label) = 20 andalso #goals (seen label) = 26)))
      ["T11, another proof, a variable of functions",
       "T11, another proof, a variable that stands alone"];
    List.app (fn (label, hyp) =>
        (found_with label
          ["\<lbrakk>finite Ai; " ^ hyp ^ "; " ^ hyp ^ "\<rbrakk> \<Longrightarrow> finite (rtw (qtw 0))"];
         expect (label ^ ", by simp")
          (AList.lookup (op =) (! simps) (label ^ ", by simp") = SOME ("open", "open"))))
      [("needed twice, a variable of functions",
        "(\<forall>z. ptw (?V z) = qtw z) \<and> (\<forall>z. rtw (ptw (?V z)) = Ai)"),
       ("needed twice, a variable that stands alone", "ptw ?v = qtw 0 \<and> rtw (ptw ?v) = Ai")];
    List.app (fn label =>
        (found_with label [];
         expect (label ^ ", by simp")
          (AList.lookup (op =) (! simps) (label ^ ", by simp") = SOME ("closed", "open"))))
      ["two hypotheses, a variable of functions", "two hypotheses, a variable that stands alone"];
    found_with "T12, closed" [];
    found_with "T12, left" ["\<And>i. i < ?m \<Longrightarrow> i < 5"];
    found_with "T7, x = y" [];
    found_with "T7, y = x" [];
    found_with "T8, orders" [];
    found_with "T8, nat" [];
    found_with "a literal premise, the method" [];
    expect "a literal premise, the attribute"
      (length (#conditions (seen "a literal premise, the attribute")) = 1);
    found_with "T17" ["\<And>x. a = b \<Longrightarrow> Q17 (f17 (a + 0))"];
    found_with "T17, without the equation" [];
    found_with "T17, rewriting and lookup" [];
    found_with "T17, without the equation, rewriting and lookup" [];
    found_with "J1, a joined condition" ["cJP x \<or> cJQ x"];
    found_with "J2, a joined condition that is a premise, the method" [];
    expect "J3, a joined condition that is a premise, the attribute"
      (#conditions (seen "J3, a joined condition that is a premise, the attribute") =
        ["cJP x \<or> cJQ x"]);
    found_with "J4, a shared condition" ["cJP x \<or> cJQ x \<Longrightarrow> cJA x"];
    found_with "J5, a joined condition under a wrapper"
      ["\<And>i. i < n9 \<Longrightarrow> cJP (je i) \<or> cJQ (je i)"];
    found_with "J5b, under a wrapper, a premise" [];
    found_with "J6, a joined condition that holds" [];
    theorem "J6, a joined condition that holds" "kc (jn x)";
    found_with "J6, no closing" ["cJP x \<or> \<not> cJP x"];
    expect "T6, grp (center G) served across a hypothesis that its solution does not use"
      (#keys (seen "T6, cyclic first") = 4 andalso #keys (seen "T6, central first") = 4);
    found_with "S1, a closing below a solved goal" ["cA"];
    theorem "S1, a closing below a solved goal" "cA \<Longrightarrow> grp (ppg G)";
    found_with "S2, a solution that rests on no hypothesis" [];
    expect "S2, its second premise served"
      (#keys (seen "S2, a solution that rests on no hypothesis") = 2);
    found_with "S3, a wrapper that is no copy" [];
    found_with "S3, a variable of functions" [];
    found_with "W4, a wrapper of the shape of one in force, its parameter in the goal" [];
    found_with "T7, the equation after the fact" [];
    List.app (fn label =>
        expect (label ^ ", closed by the solver concept_fact")
          (AList.lookup (op =) (! simps) label = SOME ("closed", "open")))
      ["T7, x = y, by simp", "T7, x = y, by simp (no_asm)", "T7, y = x, by simp",
       "T7, y = x, by simp (no_asm)", "T7, the equation after the fact, by simp",
       "T7, the equation after the fact, by simp (no_asm)",
       "an equation of a term that only the condition has, by simp",
       "a concept fact from a premise in a closing, by simp"];
    found_with "the memo, one subgoal under different numbers of hypotheses in force"
      ["a = b \<Longrightarrow> Q17 (f17 (a + 0))"];
    expect "a host premise under its conditions"
      (AList.lookup (op =) (! hosts) "a host premise under its conditions" = SOME true);
    found_with "a procedure that proves from a premise of the call, the method" [];
    found_with "a procedure that proves from a premise of the call, the attribute" ["kc K"];
    expect "a procedure that proves from a condition of a host"
      (AList.lookup (op =) (! hosts) "a procedure that proves from a condition of a host" =
        SOME true);
    expect "a procedure that proves from a premise of a lemma"
      (AList.lookup (op =) (! coverings) "a procedure that proves from a premise of a lemma" =
        SOME "by kc (kn 0)");
    expect "a procedure that proves from a premise of a rule"
      (AList.lookup (op =) (! declarations) "a procedure that proves from a premise of a rule" =
        SOME ["kc (kn 0)", "kc ?K \<Longrightarrow> kc (kn 0)"]);
    found_with "M5, a goal solved under a hypothesis is not proved for the call" ["cL G"];
    theorem "M5, a goal solved under a hypothesis is not proved for the call"
      "cL G \<Longrightarrow> grp (tg G)";
    expect "M5, the search inside takes no theorem proved under the hypothesis"
      (not (null (! pg_outcomes)) andalso
        forall (not o String.isSubstring "proved in the call") (! pg_outcomes));
    List.app (fn label =>
        let val r = seen label in
          expect (label ^ ", one condition in HHF normal form")
            (#found r andalso length (#conditions r) = 1 andalso #hhf r andalso #hyps_ok r)
        end)
      ["a condition with a parameter of its own under a wrapper, the method",
       "a condition with a parameter of its own under a wrapper, the attribute"];
    expect "J6, the trace"
      (AList.lookup (op =) (! traces) "J6, the trace" =
        SOME "a condition was closed by the simplifier:\n  condition: cJP x \<or> \<not> cJP x")
  end;

end
\<close>

text \<open>One proof with the facts g, h and q; the cases run one after the other, the checks at the
  end, in one command: two diagnostic commands run side by side.  A failed check fails the
  proof.\<close>

lemma
  fixes G :: "'a grp" and H :: "'a set" and n :: nat and F :: "nat \<Rightarrow> 'b kc"
    and a b :: nat
  assumes g [concept_intro]: "grp G" and h: "\<And>i. i < n \<Longrightarrow> kc (F i)"
    and q: "Q17 (f17 a)"
  shows True
proof -
  ML_val \<open>(HT.run_all \<^context>; HT.check ())\<close>
  show ?thesis ..
qed

end
