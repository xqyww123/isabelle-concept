theory Search_Nested_Test
  imports Search_Test
begin

text \<open>Searches that the selector Simpset starts while a search simplifies a goal or a
  condition.  The unconditional_fact of concept_fact.ML proves what such a search finds.\<close>


text \<open>The tests of the search use procedures of their own in the place of the solver
  concept_fact, which that file puts into the simpset of the theory; it is switched off here.\<close>

declare [[concept_fact_solver_in_simp = false]]

text \<open>A procedure of the selector Simpset on concept facts, as condition_proc of
  concept_fact.ML: a concept fact that a search proves without conditions is true.  It counts
  its calls.\<close>

ML \<open>
  val calls = Unsynchronized.ref 0;
  (*how often a goal on tick _ was given its form: proving a fact again tells its goals again,
    taking it does not*)
  val ticks = Unsynchronized.ref 0;
  fun counts () =
    "; calls " ^ string_of_int (! calls) ^
    (if ! ticks = 0 then "" else "; ticks " ^ string_of_int (! ticks));
\<close>

ML \<open>
  fun condition_proc ctxt ct =
    (Unsynchronized.inc calls;
     Concept_Fact.unconditional_fact
       (Concept_Search.simplifier (SOME (Config.get ctxt Concept_Type.condition_solver_step_limit)))
       ctxt (HOLogic.mk_Trueprop (Thm.term_of ct))
     |> Option.map (fn th => th RS @{thm Eq_TrueI}));
\<close>

simproc_setup passive concept_condition ("grp G" | "cgrp G") = \<open>K condition_proc\<close>
simproc_setup passive mon_condition ("mon M") = \<open>K condition_proc\<close>

axiomatization core :: "'a grp \<Rightarrow> 'a set"
    and pair :: "'a grp \<Rightarrow> 'a grp"
    and pt :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and lcore :: "'a grp \<Rightarrow> 'a set"
    and lp :: "'a grp \<Rightarrow> 'a grp"
    and spin :: "nat \<Rightarrow> 'a set \<Rightarrow> 'a set"
    and qcore :: "'a grp \<Rightarrow> 'a set"
    and rcore :: "'a grp \<Rightarrow> 'a set"
    and lq :: "'a grp \<Rightarrow> 'a grp"
    and lr :: "'a grp \<Rightarrow> 'a grp"
    and far :: "'a grp \<Rightarrow> 'a grp"
    and pu :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and probe :: "'a grp \<Rightarrow> bool"
    and pcore :: "'a grp \<Rightarrow> 'a set"
    and pv :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and box :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and bcore :: "'a grp \<Rightarrow> 'a set"
    and lb :: "'a grp \<Rightarrow> 'a grp"
    and pair2 :: "'a grp \<Rightarrow> 'a grp"
    and probe0 :: "'a grp \<Rightarrow> bool"
    and p0core :: "'a grp \<Rightarrow> 'a set"
    and pw :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and la :: "'a grp \<Rightarrow> 'a grp"
    and law :: "'a grp \<Rightarrow> 'a grp"
    and lav :: "'a grp \<Rightarrow> 'a grp"
    and lqa :: "'a grp \<Rightarrow> 'a grp"
    and acore :: "'a grp \<Rightarrow> 'a set"
    and cen :: "'a grp \<Rightarrow> 'a grp"
    and ccore :: "'a grp \<Rightarrow> 'a set"
    and lqc :: "'a grp \<Rightarrow> 'a grp"
    and paira :: "'a grp \<Rightarrow> 'a grp"
    and boxc :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and b2core :: "'a grp \<Rightarrow> 'a set"
    and lb2 :: "'a grp \<Rightarrow> 'a grp"
    and lz :: "'a grp \<Rightarrow> 'a grp"
    and lw :: "'a grp \<Rightarrow> 'a grp"
    and zcore :: "'a grp \<Rightarrow> 'a set"
    and gcore :: "nat set \<Rightarrow> 'a grp \<Rightarrow> nat set"
    and boxd :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and boxn :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and uf :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and st :: "'a grp \<Rightarrow> 'a grp"
    and sa :: "'a grp \<Rightarrow> 'a grp"
    and sb :: "'a grp \<Rightarrow> 'a grp"
    and sd :: "'a grp \<Rightarrow> 'a grp"
    and sq1 :: "'a grp \<Rightarrow> 'a grp"
    and sq2 :: "'a grp \<Rightarrow> 'a grp"
    and s1core :: "'a grp \<Rightarrow> 'a set"
    and s2core :: "'a grp \<Rightarrow> 'a set"
    and ut :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and ua :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and ub :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and uq :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and ud :: "'a grp \<Rightarrow> 'a grp"
    and u1core :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a set"
    and lt :: "'a grp \<Rightarrow> 'a grp"
    and lx :: "'a grp \<Rightarrow> 'a grp"
    and xcore :: "'a grp \<Rightarrow> 'a set"
    and probex :: "'a grp \<Rightarrow> bool"
    and mcore :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a set"
    and l1core :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a set"
    and lloc :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
    and lbox :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and ll1 :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and ll2 :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and ll3 :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and vt :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and vs :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and vp :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and vi :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and vr :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and vq :: "'a grp \<Rightarrow> 'a grp"
    and vh :: "'a grp \<Rightarrow> 'a grp"
    and vk :: "'a grp \<Rightarrow> 'a grp"
    and vz :: "'a grp \<Rightarrow> 'a grp"
    and vcore :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a set"
    and v2core :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a set"
    and wt :: "'a grp \<Rightarrow> 'a grp"
    and wz :: "'a grp \<Rightarrow> 'a grp"
    and ws :: "'a grp \<Rightarrow> 'a grp"
    and wp :: "'a grp \<Rightarrow> 'a grp"
    and wx :: "'a grp \<Rightarrow> 'a grp"
    and wy :: "'a grp \<Rightarrow> 'a grp"
    and wcore :: "'a grp \<Rightarrow> 'a set"
    and w3core :: "'a grp \<Rightarrow> 'a set"
    and w4core :: "'a grp \<Rightarrow> 'a set"
    and probez :: "'a grp \<Rightarrow> bool"
    and lt2 :: "'a grp \<Rightarrow> 'a grp"
    and lx2 :: "'a grp \<Rightarrow> 'a grp"
    and x2core :: "'a grp \<Rightarrow> 'a set"
    and kz :: "'a grp \<Rightarrow> 'a grp"
    and ka :: "'a grp \<Rightarrow> 'a grp"
    and kb :: "'a grp \<Rightarrow> 'a grp"
    and kx :: "'a grp \<Rightarrow> 'a grp"
    and kcore :: "'a grp \<Rightarrow> 'a set"
    and Q :: "nat \<Rightarrow> bool"
    and hcore :: "'a grp \<Rightarrow> nat set \<Rightarrow> 'a set"
    and q2core :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a set"
    and et :: "'a grp \<Rightarrow> 'a grp"
    and es :: "'a grp \<Rightarrow> 'a grp"
    and ek :: "'a grp \<Rightarrow> 'a grp"
    and ew :: "'a grp \<Rightarrow> 'a grp"
    and ep :: "'a grp \<Rightarrow> 'a grp"
    and er :: "'a grp \<Rightarrow> 'a grp"
    and ey :: "'a grp \<Rightarrow> 'a grp"
    and ecore :: "'a grp \<Rightarrow> 'a set"
    and e2core :: "'a grp \<Rightarrow> 'a set"
    and foo :: "'a grp \<Rightarrow> 'a grp"
    and tick :: "'a grp \<Rightarrow> 'a grp"
    and tcen :: "'a grp \<Rightarrow> 'a grp"
    and tcore :: "'a grp \<Rightarrow> 'a set"
    and tpair :: "'a grp \<Rightarrow> 'a grp"
    and xd1 :: "'a grp \<Rightarrow> 'a grp"
    and xd2 :: "'a grp \<Rightarrow> 'a grp"
    and lu :: "'a grp \<Rightarrow> 'a grp"
    and lv :: "'a grp \<Rightarrow> 'a grp"
    and vq2 :: "'a grp \<Rightarrow> 'a grp"
    and ucore :: "'a grp \<Rightarrow> 'a set"
    and probeu :: "'a grp \<Rightarrow> bool"
    and qz :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and qw :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and q4core :: "'a grp \<Rightarrow> 'a set"
    and probe4 :: "'a grp \<Rightarrow> bool"
    and yc :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and ycore :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a set"
  where core_eq: "cgrp (center G) \<Longrightarrow> core G = mon.carrier (grp.mon G)"
    and pair_grp: "cgrp (center G) \<Longrightarrow> grp (sub G (core G)) \<Longrightarrow> grp (pair G)"
    and pt_grp: "x \<in> core G \<Longrightarrow> grp (pt G x)"
    and lcore_eq: "cgrp (lp G) \<Longrightarrow> lcore G = mon.carrier (grp.mon G)"
    and lp_sub: "grp (sub G (lcore G)) \<Longrightarrow> cgrp (lp G)"
    and lp_cyclic: "grp G \<Longrightarrow> cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> cgrp (lp G)"
    and spin_eq: "spin n A = spin (Suc n) A"
    and qcore_eq: "cgrp (lq G) \<Longrightarrow> qcore G = mon.carrier (grp.mon G)"
    and rcore_eq: "cgrp (lr G) \<Longrightarrow> rcore G = mon.carrier (grp.mon G)"
    and lq_sub: "grp (sub G (rcore G)) \<Longrightarrow> cgrp (lq G)"
    and lr_sub: "grp (sub G (qcore G)) \<Longrightarrow> cgrp (lr G)"
    and lr_cyclic: "grp G \<Longrightarrow> cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> cgrp (lr G)"
    and far_grp: "grp (sub G (core G)) \<Longrightarrow> grp (far G)"
    and pu_grp: "x \<in> core G \<Longrightarrow> grp (pu G x)"
    and pcore_eq: "probe G \<Longrightarrow> pcore G = mon.carrier (grp.mon G)"
    and pv_grp: "x \<in> pcore G \<Longrightarrow> grp (pv G x)"
    and box_grp: "grp G \<Longrightarrow> grp (box G A)"
    and bcore_eq: "cgrp (lb G) \<Longrightarrow> bcore G = mon.carrier (grp.mon G)"
    and lb_box: "grp (box G (core G)) \<Longrightarrow> cgrp (lb G)"
    and pair2_grp: "cgrp (center G) \<Longrightarrow> grp (sub G (bcore G)) \<Longrightarrow> grp (pair2 G)"
    and p0core_eq: "probe0 G \<Longrightarrow> p0core G = mon.carrier (grp.mon G)"
    and pw_grp: "x \<in> p0core G \<Longrightarrow> grp (pw G x)"
    and law_eq: "law G = la G"
    and lav_eq: "lav G = la G"
    and acore_eq: "cgrp (lqa G) \<Longrightarrow> acore G = mon.carrier (grp.mon G)"
    and la_sub: "grp (sub G (acore G)) \<Longrightarrow> cgrp (la G)"
    and la_cyclic: "grp G \<Longrightarrow> cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> cgrp (la G)"
    and lqa_lav: "cgrp (lav G) \<Longrightarrow> cgrp (lqa G)"
    and cen_eq: "cen G = center G"
    and ccore_eq: "cgrp (lqc G) \<Longrightarrow> ccore G = mon.carrier (grp.mon G)"
    and lqc_cen: "cgrp (cen G) \<Longrightarrow> cgrp (lqc G)"
    and paira_grp: "cgrp (center G) \<Longrightarrow> grp (sub G (ccore G)) \<Longrightarrow> grp (paira G)"
    and boxc_grp: "grp G \<Longrightarrow> grp (boxc G (mon.carrier (grp.mon G)))"
    and b2core_eq: "cgrp (lb2 G) \<Longrightarrow> b2core G = mon.carrier (grp.mon G)"
    and lb2_boxc: "grp (boxc G (core G)) \<Longrightarrow> cgrp (lb2 G)"
    and lz_sub: "grp (sub G (zcore G)) \<Longrightarrow> cgrp (lz G)"
    and zcore_eq: "cgrp (lw G) \<Longrightarrow> zcore G = mon.carrier (grp.mon G)"
    and lw_z: "cgrp (lz G) \<Longrightarrow> cgrp (lw G)"
    and lw_g: "grp G \<Longrightarrow> cgrp (lw G)"
    and gcore_eq: "grp (gprod I (\<lambda>i. center G)) \<Longrightarrow> gcore I G = I"
    and boxd_any: "grp G \<Longrightarrow> grp (boxd G A)"
    and uf_grp: "grp G \<Longrightarrow> grp (uf G n)"
    and s1core_eq: "cgrp (sq1 G) \<Longrightarrow> s1core G = mon.carrier (grp.mon G)"
    and s2core_eq: "cgrp (sq2 G) \<Longrightarrow> s2core G = mon.carrier (grp.mon G)"
    and sq1_b: "cgrp (sb G) \<Longrightarrow> cgrp (sq1 G)"
    and sq2_b: "cgrp (sb G) \<Longrightarrow> cgrp (sq2 G)"
    and st_b: "cgrp (sb G) \<Longrightarrow> cgrp (st G)"
    and st_a: "cgrp (sa G) \<Longrightarrow> cgrp (st G)"
    and sa_box: "grp (boxn G (s1core G)) \<Longrightarrow> cgrp (sa G)"
    and sb_d: "cgrp (sd G) \<Longrightarrow> cgrp (sb G)"
    and sb_f: "grp (uf G 0) \<Longrightarrow> grp (uf G 1) \<Longrightarrow> grp (uf G 2) \<Longrightarrow> cgrp (sb G)"
    and sd_box: "grp (boxd G (s2core G)) \<Longrightarrow> cgrp (sd G)"
    and u1core_eq: "cgrp (uq G n) \<Longrightarrow> u1core G n = mon.carrier (grp.mon G)"
    and uq_b: "cgrp (ub G n) \<Longrightarrow> cgrp (uq G n)"
    and ub_f: "grp (uf G 0) \<Longrightarrow> grp (uf G 1) \<Longrightarrow> grp (uf G 2) \<Longrightarrow> cgrp (ub G n)"
    and ub_d: "grp (ud G) \<Longrightarrow> cgrp (ub G 1)"
    and ud_b: "cgrp (ub G 1) \<Longrightarrow> grp (ud G)"
    and ut_b: "cgrp (ub G n) \<Longrightarrow> cgrp (ut G n)"
    and ut_a0: "cgrp (ua G 0) \<Longrightarrow> cgrp (ub G 0) \<Longrightarrow> cgrp (ut G 0)"
    and ut_a1: "cgrp (ua G 1) \<Longrightarrow> cgrp (ut G 1)"
    and ua_0: "grp (boxd G (u1core G 0)) \<Longrightarrow> cgrp (ua G 0)"
    and ua_1: "grp (boxn G (u1core G 1)) \<Longrightarrow> cgrp (ua G 1)"
    and xcore_eq: "probex G \<Longrightarrow> xcore G = mon.carrier (grp.mon G)"
    and lt_box: "grp (box G (xcore G)) \<Longrightarrow> cgrp (lt G)"
    and lx_cyclic: "grp G \<Longrightarrow> cyclic (core G) \<Longrightarrow> cgrp (lx G)"
    and lx_t: "cgrp (lt G) \<Longrightarrow> cgrp (lx G)"
    and mcore_eq:
      "mon (pam.mon (grp.mon G) (core G')) \<Longrightarrow> mcore G G' = mon.carrier (grp.mon G)"
    and l1core_eq: "cgrp (lloc G G') \<Longrightarrow> l1core G G' = mon.carrier (grp.mon G)"
    and lloc_box: "grp (lbox G (core G')) \<Longrightarrow> cgrp (lloc G G')"
    and lbox_grp: "grp G \<Longrightarrow> grp (lbox G (mon.carrier (grp.mon G')))"
    and ll1_grp:
      "(cgrp (center G') \<longrightarrow> x \<in> l1core G G') \<Longrightarrow> x \<in> l1core G G' \<Longrightarrow> grp (ll1 G G' x)"
    and ll2_grp:
      "x \<in> tcore G \<Longrightarrow> (cgrp (center G') \<longrightarrow> x \<in> tcore G) \<Longrightarrow> grp (ll2 G G' x)"
    and ll3_grp:
      "(cgrp (center G') \<longrightarrow> x \<in> tcore G) \<Longrightarrow> x \<in> tcore G \<Longrightarrow> y \<in> tcore G \<Longrightarrow>
        grp (ll3 G G' x y)"
    and vcore_eq: "cgrp (vs G n) \<Longrightarrow> vcore G n = mon.carrier (grp.mon G)"
    and v2core_eq: "cgrp (vr G n) \<Longrightarrow> v2core G n = mon.carrier (grp.mon G)"
    and vt_h: "grp (box G (vcore G n)) \<Longrightarrow> cgrp (vt G n)"
    and vp_i: "cgrp (vi G n) \<Longrightarrow> cgrp (vp G n)"
    and vi_g: "grp (box G (v2core G n)) \<Longrightarrow> cgrp (vi G n)"
    and vr_t: "cgrp (vt G n) \<Longrightarrow> cgrp (vr G n)"
    and vr_p: "cgrp (vp G n) \<Longrightarrow> cgrp (vr G n)"
    and vs_0: "cgrp (vp G 0) \<Longrightarrow> cgrp (vi G 0) \<Longrightarrow> cgrp (vs G 0)"
    and vs_1: "cgrp (vp G 1) \<Longrightarrow> cgrp (vi G 1) \<Longrightarrow> cgrp (vk G) \<Longrightarrow> cgrp (vs G 1)"
    and vs_2: "cgrp (vp G 2) \<Longrightarrow> cgrp (vi G 2) \<Longrightarrow> cgrp (vs G 2)"
    and vp_q0: "cgrp (vh G) \<Longrightarrow> cgrp (vp G 0)"
    and vh_q: "cgrp (vq G) \<Longrightarrow> cgrp (vh G)"
    and vp_q1: "cgrp (vh G) \<Longrightarrow> cgrp (vp G 1)"
    and vq_g: "grp G \<Longrightarrow> cgrp (vq G)"
    and vt_q2: "cgrp (vq G) \<Longrightarrow> cgrp (vt G 2)"
    and vz_t: "cgrp (vt G 2) \<Longrightarrow> cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> cgrp (vz G)"
    and wcore_eq: "cgrp (ws G) \<Longrightarrow> wcore G = mon.carrier (grp.mon G)"
    and w3core_eq: "probez G \<Longrightarrow> w3core G = mon.carrier (grp.mon G)"
    and w4core_eq: "cgrp (wy G) \<Longrightarrow> w4core G = mon.carrier (grp.mon G)"
    and wz_t: "cgrp (wt G) \<Longrightarrow> cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> cgrp (wz G)"
    and wt_h: "grp (box G (wcore G)) \<Longrightarrow> cgrp (wt G)"
    and wt_q: "cgrp (vq G) \<Longrightarrow> cgrp (wt G)"
    and ws_p: "cgrp (wp G) \<Longrightarrow> cgrp (ws G)"
    and wp_g: "grp (box G (w3core G)) \<Longrightarrow> cgrp (wp G)"
    and wx_t: "cgrp (wt G) \<Longrightarrow> cgrp (wx G)"
    and wx_c: "grp G \<Longrightarrow> cyclic (w4core G) \<Longrightarrow> cgrp (wx G)"
    and wy_p: "cgrp (wp G) \<Longrightarrow> cgrp (wy G)"
    and x2core_eq: "cgrp (lx2 G) \<Longrightarrow> x2core G = mon.carrier (grp.mon G)"
    and lt2_box: "grp (box G (x2core G)) \<Longrightarrow> cgrp (lt2 G)"
    and lx2_t: "cgrp (lt2 G) \<Longrightarrow> cgrp (lx2 G)"
    and lx2_q: "cgrp (vq G) \<Longrightarrow> cgrp (lx2 G)"
    and kcore_eq: "cgrp (kx G) \<Longrightarrow> kcore G = mon.carrier (grp.mon G)"
    and kz_a: "cgrp (ka G) \<Longrightarrow> cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> cgrp (kz G)"
    and ka_b: "cgrp (kb G) \<Longrightarrow> cgrp (ka G)"
    and ka_q: "cgrp (vq G) \<Longrightarrow> cgrp (ka G)"
    and kb_p: "grp (box G (kcore G)) \<Longrightarrow> cgrp (kb G)"
    and kx_a: "cgrp (ka G) \<Longrightarrow> cgrp (kx G)"
    and kx_b: "cgrp (kb G) \<Longrightarrow> cgrp (kx G)"
    and hcore_eq: "grp (gprod I (\<lambda>i. boxc G (q2core G i))) \<Longrightarrow> hcore G I = mon.carrier (grp.mon G)"
    and q2core_eq: "Q i \<Longrightarrow> q2core G i = mon.carrier (grp.mon G)"
    and ecore_eq: "cgrp (es G) \<Longrightarrow> ecore G = mon.carrier (grp.mon G)"
    and e2core_eq: "cgrp (er G) \<Longrightarrow> e2core G = mon.carrier (grp.mon G)"
    and et_h: "grp (box G (ecore G)) \<Longrightarrow> cgrp (et G)"
    and es_k: "cgrp (ek G) \<Longrightarrow> cgrp (es G)"
    and ek_p: "cgrp (ep G) \<Longrightarrow> cgrp (ew G) \<Longrightarrow> cgrp (ek G)"
    and ep_g: "grp (box G (e2core G)) \<Longrightarrow> cgrp (ep G)"
    and ep_q: "cgrp (vq G) \<Longrightarrow> cgrp (ep G)"
    and er_y: "cgrp (ey G) \<Longrightarrow> cgrp (ew G) \<Longrightarrow> cgrp (er G)"
    and er_p: "cgrp (ep G) \<Longrightarrow> cgrp (ew G) \<Longrightarrow> cgrp (er G)"
    and er_k: "cgrp (ek G) \<Longrightarrow> cgrp (er G)"
    and ey_t: "cgrp (et G) \<Longrightarrow> cgrp (ey G)"
    and ey_g: "grp G \<Longrightarrow> cgrp (ey G)"
    and qz_grp: "x \<in> pcore G \<Longrightarrow> grp (qz G x)"
    and q4core_eq: "probe4 G \<Longrightarrow> q4core G = mon.carrier (grp.mon G)"
    and qw_grp: "x \<in> q4core G \<Longrightarrow> grp (qw G x)"
    and foo_grp: "cgrp (yc G y) \<Longrightarrow> grp (box G (ycore G y)) \<Longrightarrow> grp (foo G)"
    and ycore_eq: "cgrp (yc G y) \<Longrightarrow> ycore G y = mon.carrier (grp.mon G)"
    and yc_cgrp: "grp (tick G) \<Longrightarrow> cgrp (yc G y)"
    and tick_grp: "grp G \<Longrightarrow> grp (tick G)"
    and tcore_eq: "cgrp (tcen G) \<Longrightarrow> tcore G = mon.carrier (grp.mon G)"
    and tcen_comm: "grp (tick G) \<Longrightarrow> cgrp (tcen G)"
    and tpair_grp: "grp (box G (spin 0 (tcore G))) \<Longrightarrow> grp (box G (tcore G)) \<Longrightarrow> grp (tpair G)"
    and lx_deep: "grp (xd1 G) \<Longrightarrow> central G (mon.carrier (grp.mon G)) \<Longrightarrow> cgrp (lx G)"
    and xd1_2: "grp (xd2 G) \<Longrightarrow> grp (xd1 G)"
    and xd2_sub: "grp (sub G (mon.carrier (grp.mon G))) \<Longrightarrow> grp (xd2 G)"
    and ucore_eq: "probeu G \<Longrightarrow> ucore G = mon.carrier (grp.mon G)"
    and lu_box: "grp (box G (ucore G)) \<Longrightarrow> cgrp (lu G)"
    and lv_t: "cgrp (lu G) \<Longrightarrow> cgrp (lv G)"
    and lv_c: "cgrp (vq2 G) \<Longrightarrow> cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> cgrp (lv G)"
    and vq2_c: "grp G \<Longrightarrow> cyclic (core G) \<Longrightarrow> cgrp (vq2 G)"

declare pair_grp [concept_intro] and pt_grp [concept_intro!]
declare lp_sub [concept_intro] and lp_cyclic [concept_intro]
declare lq_sub [concept_intro] and lr_sub [concept_intro] and lr_cyclic [concept_intro]
declare far_grp [concept_intro] and pu_grp [concept_intro] and pv_grp [concept_intro]
declare box_grp [concept_intro] and lb_box [concept_intro] and pair2_grp [concept_intro]
declare pw_grp [concept_intro] and la_sub [concept_intro] and la_cyclic [concept_intro]
declare lqa_lav [concept_intro] and lqc_cen [concept_intro] and paira_grp [concept_intro]
declare boxc_grp [concept_intro] and lb2_boxc [concept_intro] and lz_sub [concept_intro]
declare lw_z [concept_intro] and lw_g [concept_intro]
declare boxd_any [concept_intro] and uf_grp [concept_intro]
declare sq1_b [concept_intro] and sq2_b [concept_intro] and st_b [concept_intro]
declare st_a [concept_intro] and sa_box [concept_intro] and sb_d [concept_intro]
declare sb_f [concept_intro] and sd_box [concept_intro]
declare uq_b [concept_intro] and ub_f [concept_intro] and ub_d [concept_intro]
declare ud_b [concept_intro] and ut_b [concept_intro] and ut_a0 [concept_intro]
declare ut_a1 [concept_intro] and ua_0 [concept_intro] and ua_1 [concept_intro]
declare lt_box [concept_intro] and lx_cyclic [concept_intro] and lx_t [concept_intro]
declare tick_grp [concept_intro] and tcen_comm [concept_intro] and tpair_grp [concept_intro]
declare lx_deep [concept_intro] and xd1_2 [concept_intro] and xd2_sub [concept_intro]
declare lu_box [concept_intro] and lv_t [concept_intro] and lv_c [concept_intro]
declare vq2_c [concept_intro] and qz_grp [concept_intro!] and qw_grp [concept_intro]
declare lloc_box [concept_intro] and lbox_grp [concept_intro] and ll1_grp [concept_intro]
declare ll2_grp [concept_intro] and ll3_grp [concept_intro]
declare vt_h [concept_intro] and vt_q2 [concept_intro] and vz_t [concept_intro]
declare vp_i [concept_intro!] and vi_g [concept_intro!] and vr_t [concept_intro!]
declare vr_p [concept_intro!] and vs_0 [concept_intro!] and vs_1 [concept_intro!]
declare vs_2 [concept_intro!] and vp_q0 [concept_intro!] and vp_q1 [concept_intro!]
declare vh_q [concept_intro!]
declare vq_g [concept_intro!] and yc_cgrp [concept_intro]
declare wz_t [concept_intro] and wt_h [concept_intro] and wt_q [concept_intro]
declare ws_p [concept_intro!] and wp_g [concept_intro!] and wx_t [concept_intro]
declare wx_c [concept_intro] and wy_p [concept_intro]
declare lt2_box [concept_intro] and lx2_t [concept_intro] and lx2_q [concept_intro]
declare kz_a [concept_intro] and ka_b [concept_intro!] and ka_q [concept_intro!]
declare kb_p [concept_intro!] and kx_a [concept_intro!] and kx_b [concept_intro!]
declare et_h [concept_intro] and es_k [concept_intro!] and ek_p [concept_intro!]
declare ep_g [concept_intro!] and ep_q [concept_intro!] and er_y [concept_intro!]
declare er_p [concept_intro!] and er_k [concept_intro!] and ey_t [concept_intro!]
declare ey_g [concept_intro!] and foo_grp [concept_intro]

text \<open>A procedure that searches for cgrp (lp G) with conditions and makes nothing of what it
  finds.\<close>

simproc_setup passive probing ("probe G") = \<open>fn _ => fn ctxt => fn ct =>
  (Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt
    (HOLogic.mk_Trueprop
      (Syntax.check_term ctxt
        (Const (\<^const_name>\<open>cgrp\<close>, dummyT) $
          (Const (\<^const_name>\<open>lp\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct)))));
   NONE)\<close>

text \<open>The same for grp (pt G (mon.one (grp.mon G))), whose solution is at the distance 0 and leaves a
  condition that is simplified by a search inside.\<close>

simproc_setup passive probing0 ("probe0 G") = \<open>fn _ => fn ctxt => fn ct =>
  let val g = Thm.term_of (Thm.dest_arg ct) in
    Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt
      (HOLogic.mk_Trueprop
        (Syntax.check_term ctxt
          (Const (\<^const_name>\<open>grp\<close>, dummyT) $
            (Const (\<^const_name>\<open>pt\<close>, dummyT) $ g $
              (Const (\<^const_name>\<open>mon.one\<close>, dummyT) $
                (Const (\<^const_name>\<open>grp.mon\<close>, dummyT) $ g))))));
    NONE
  end\<close>

text \<open>cgrp (lt4 G) by cgrp (lt G), or with a condition.\<close>

axiomatization lt4 :: "'a grp \<Rightarrow> 'a grp"
  where lt4_t: "cgrp (lt G) \<Longrightarrow> cgrp (lt4 G)"
    and lt4_c: "cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> cgrp (lt4 G)"

declare lt4_t [concept_intro] and lt4_c [concept_intro]

text \<open>The same for cgrp (lx G), one of whose rules has cgrp (lt G) as its premise.\<close>

simproc_setup passive probingx ("probex G") = \<open>fn _ => fn ctxt => fn ct =>
  (Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt
    (HOLogic.mk_Trueprop
      (Syntax.check_term ctxt
        (Const (\<^const_name>\<open>cgrp\<close>, dummyT) $
          (Const (\<^const_name>\<open>lx\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct)))));
   NONE)\<close>

text \<open>The same for cgrp (wx G), one of whose rules has cgrp (wt G) as its premise, and the
  other a condition that the selector Simpset simplifies with cgrp (wy G).\<close>

simproc_setup passive probingz ("probez G") = \<open>fn _ => fn ctxt => fn ct =>
  (Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt
    (HOLogic.mk_Trueprop
      (Syntax.check_term ctxt
        (Const (\<^const_name>\<open>cgrp\<close>, dummyT) $
          (Const (\<^const_name>\<open>wx\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct)))));
   NONE)\<close>

text \<open>The same for grp (qz G (mon.one (grp.mon G))), whose solution is at the distance 0 and leaves a
  condition that the procedure probing simplifies.\<close>

simproc_setup passive probing4 ("probe4 G") = \<open>fn _ => fn ctxt => fn ct =>
  let val g = Thm.term_of (Thm.dest_arg ct) in
    Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt
      (HOLogic.mk_Trueprop
        (Syntax.check_term ctxt
          (Const (\<^const_name>\<open>grp\<close>, dummyT) $
            (Const (\<^const_name>\<open>qz\<close>, dummyT) $ g $
              (Const (\<^const_name>\<open>mon.one\<close>, dummyT) $
                (Const (\<^const_name>\<open>grp.mon\<close>, dummyT) $ g))))));
    NONE
  end\<close>

text \<open>The same for cgrp (lv G); and a procedure that counts how often a term tick _ is met
  and makes nothing of it.\<close>

simproc_setup passive probingu ("probeu G") = \<open>fn _ => fn ctxt => fn ct =>
  (Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt
    (HOLogic.mk_Trueprop
      (Syntax.check_term ctxt
        (Const (\<^const_name>\<open>cgrp\<close>, dummyT) $
          (Const (\<^const_name>\<open>lv\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct)))));
   NONE)\<close>

simproc_setup passive ticking ("tick G") = \<open>fn _ => fn _ => fn _ =>
  (Unsynchronized.inc ticks; NONE)\<close>

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (fn ctxt =>
  ctxt |> Simplifier.add_proc \<^simproc>\<open>concept_condition\<close>
  |> Simplifier.add_proc \<^simproc>\<open>mon_condition\<close>
  |> Simplifier.add_proc \<^simproc>\<open>probing\<close>
  |> Simplifier.add_proc \<^simproc>\<open>probing0\<close>
  |> Simplifier.add_proc \<^simproc>\<open>probingx\<close>
  |> Simplifier.add_proc \<^simproc>\<open>probingz\<close>
  |> Simplifier.add_proc \<^simproc>\<open>probingu\<close>
  |> Simplifier.add_proc \<^simproc>\<open>ticking\<close>
  |> Simplifier.add_proc \<^simproc>\<open>probing4\<close>
  |> fold Simplifier.add_simp
    @{thms core_eq lcore_eq spin_eq qcore_eq rcore_eq pcore_eq bcore_eq p0core_eq law_eq lav_eq
      acore_eq cen_eq ccore_eq b2core_eq zcore_eq gcore_eq s1core_eq s2core_eq u1core_eq
      xcore_eq mcore_eq l1core_eq vcore_eq v2core_eq ycore_eq wcore_eq w3core_eq w4core_eq
      x2core_eq kcore_eq hcore_eq q2core_eq ecore_eq e2core_eq tcore_eq ucore_eq q4core_eq}))\<close>

text \<open>The theorem that prove makes of what a search finds: the conditions ==> the goal.  It
  assumes no more than the context does.\<close>

ML \<open>
  fun proving ctxt limit s =
    (calls := 0; ticks := 0;
     (case
       Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing}
         (Config.put Concept_Search.goal_limit limit ctxt) (S.goal ctxt s)
      of
       S.I.Found {value, ...} =>
         let
           val th = Concept_Search.prove ctxt value;
           val extra =
             subtract (op aconv) (map Thm.prop_of (Assumption.all_prems_of ctxt)) (Thm.hyps_of th);
         in
           S.derivation ctxt (#derivation value) ^ " |- " ^ S.show ctxt (Thm.prop_of th) ^
           (if null extra then ""
            else " under the hypotheses " ^ commas (map (S.show ctxt) extra))
         end
     | S.I.Failed S.I.Stopped => "stopped"
     | _ => "none") ^ counts ());
\<close>

text \<open>The searches below run with g as the one fact of the context.  The limit counts the
  goals told in all the searches of a call: a case with a limit sets the least one that
  suffices, or fewer.  The numbers of calls are those of the procedure; one run of the selector
  Simpset asks it once for a condition that it meets several times.  A branch that can only
  end in a solution that contains an admitted solution of its goal tells no goal more (but the
  goal it waited for by WAIT, which it tells again first); where that goal is solved without
  conditions, that is every other branch inside it.  The limits are those of the search
  without the goals of such branches.  A solution that asks for all that another solution of
  its goal asks for, by its conditions outside every disjunction and wrapper, enters without
  the result being evaluated again, and is left out of what the search gives unless the result
  is evaluated after it: so the solution by the goal of the form where it leaves the condition
  that the goal as written leaves.\<close>

lemma
  fixes G G' :: "'a grp" and H :: "'a set" and I :: "nat set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun search limit s =
      (calls := 0; ticks := 0;
       S.search (Config.put Concept_Search.goal_limit limit ctxt) NONE s ^ counts ());
    val carrier = "mon.carrier (grp.mon G)";
    (*the same as the trace prints it to the user, in the notation of concepts*)
    val carrier_in_trace = "carrier\<^bsub>G\<^esub>";
    val trivial = carrier ^ " \<subseteq> " ^ carrier;
    (*a goal on sub G A where the selector Simpset makes the carrier of A: sub_grp on the goal
      as it is written, its condition as the selector Simpset reads it; grp G is discharged at
      the match by g*)
    fun written A =
      "sub_grp [cond " ^ A ^ " \<subseteq> " ^ carrier ^ " = " ^ trivial ^ "]";
    (*the same where the condition stays as it is written*)
    fun as_written A = "sub_grp [cond " ^ A ^ " \<subseteq> " ^ carrier ^ "]";
    val in_sub =
      "found: grp (sub G (core G)) by " ^ written "core G" ^
      "; conditions [" ^ trivial ^ "]; calls 2";
    fun in_pair solutions =
      "grp (pair G) by pair_grp [(cgrp (center G) by center_comm), " ^
      "(grp (sub G (core G)) by " ^ solutions ^ ")]; conditions [" ^ trivial ^ "]; calls 2";
    val spinning =
      "grp (sub G (spin 0 (core G))) by sub_grp [" ^
      "cond spin 0 (core G) \<subseteq> mon.carrier (grp.mon G)]; conditions [spin 0 (core G) \<subseteq> mon.carrier (grp.mon G)]; " ^
      "calls 2";
    fun lp_first n =
      "found, cut short: cgrp (lp G) by lp_cyclic [cond cyclic (mon.carrier (grp.mon G))]; " ^
      "conditions [cyclic (mon.carrier (grp.mon G))]; calls " ^ string_of_int n;
    val lp_both =
      "found: cgrp (lp G) by lp_cyclic [cond cyclic (mon.carrier (grp.mon G))] | lp_sub " ^
      "[(grp (sub G (lcore G)) by sub_grp [cond lcore G \<subseteq> mon.carrier (grp.mon G)])]; " ^
      "conditions [cyclic (mon.carrier (grp.mon G)) \<or> lcore G \<subseteq> mon.carrier (grp.mon G)]; calls 4";
    fun lr_first n =
      "found, cut short: cgrp (lr G) by lr_cyclic [cond cyclic (mon.carrier (grp.mon G))]; " ^
      "conditions [cyclic (mon.carrier (grp.mon G))]; calls " ^ string_of_int n;
    val lr_both =
      "found: cgrp (lr G) by lr_cyclic [cond cyclic (mon.carrier (grp.mon G))] | lr_sub " ^
      "[(grp (sub G (qcore G)) by sub_grp [cond qcore G \<subseteq> mon.carrier (grp.mon G)])]; " ^
      "conditions [cyclic (mon.carrier (grp.mon G)) \<or> qcore G \<subseteq> mon.carrier (grp.mon G)]; calls 6";
    fun within bound s =
      (calls := 0; ticks := 0;
       S.search (Config.put Concept_Search.max_search_distance bound ctxt) NONE s ^ counts ());
    (*where one solution is all that is wanted*)
    fun limited1 limit s =
      (calls := 0; ticks := 0;
       S.search
        (ctxt |> Config.put Concept_Search.goal_limit limit
          |> Config.put Concept_Search.max_solution_number 1) NONE s ^ counts ());
    val proving = proving ctxt;
    val _ = S.expect
     [(*core G becomes mon.carrier (grp.mon G) once cgrp (center G) is proved: the search for
        that, started where the goal is given its form, uses center_comm, whose premise grp G
        the fact g gives: it is discharged at the match, here and wherever grp G is a premise
        below.  This search uses sub_grp on the goal as it is written: the first solution, at
        the distance 0.  It leaves a condition, so the
        solutions that tie with it are collected: the one by the goal of the form, which
        takes one step more and leaves the same condition; that one enters without the result
        being evaluated again and is left out of what the search gives.  The condition is read
        by the selector Simpset, which asks for cgrp (center G) once more: the second call,
        which takes the fact from the cache*)
      ("a search inside proves the condition of a selector equation", in_sub,
        search 1000 "grp (sub G (core G))"),
      (*the goal; cgrp (center G) in the search inside; the goal of the form; cgrp (center G)
        once more where the condition is read*)
      ("this search and those inside tell four goals",
        in_sub,
        search 4 "grp (sub G (core G))"),
      (*the solution by the goal of the form has not entered the result: the search says that
        it is cut short*)
      ("with one goal less the reading of the condition is stopped: it stays as written",
        "found, cut short: grp (sub G (core G)) by sub_grp [" ^
          "cond core G \<subseteq> " ^ carrier ^ "]; conditions [core G \<subseteq> " ^ carrier ^ "]; calls 2",
        search 3 "grp (sub G (core G))"),
      ("with one goal less again the call is stopped",
        "stopped; calls 1",
        search 2 "grp (sub G (core G))"),
      (*the trace tells that the goal was also tried in its form*)
      ("the form of that goal",
        "grp (sub G (core G)) ~> grp (sub G " ^ carrier_in_trace ^ ")",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE "grp (sub G (core G))")),
      (*center_comm is used before nothing proves grp G'; the condition is simplified too.
        Five goals: the goal; cgrp (center G') and grp G' inside; and the two inside once more
        where the condition is read.  With three or four the search is cut short; with fewer
        it stops before its first solution*)
      ("the search inside finds nothing",
        "found: grp (sub G (core G')) by sub_grp [cond core G' \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [core G' \<subseteq> mon.carrier (grp.mon G)]; calls 2",
        search 5 "grp (sub G (core G'))"),
      (*pair_grp, center_comm and g, then sub_grp on the second premise; the search for
        cgrp (center G) inside proves it again, though this search has solved it: center_comm,
        whose premise grp G is discharged at the match.  pair_grp is unsafe: at
        the distance 1 the solutions that tie are collected, and the second premise has two,
        as it is written and by the goal of its form, which leave the same condition; the one
        by the goal of the form enters without the result being evaluated again and is left
        out.  That solution tells no goal of its own: grp G, which g gives, is discharged at
        the match.  So no limit lets the condition be read and leaves that solution out*)
      ("the search inside proves again what is solved around it without conditions",
        "found: " ^ in_pair (written "core G"),
        search 6 "grp (pair G)"),
      ("with one goal less the reading of the condition is stopped: it stays as written",
        "found, cut short: grp (pair G) by pair_grp [(cgrp (center G) by center_comm), " ^
          "(grp (sub G (core G)) by " ^ as_written "core G" ^ ")]; " ^
          "conditions [core G \<subseteq> " ^ carrier ^ "]; calls 2",
        search 5 "grp (pair G)"),
      ("stopped before the first solution",
        "stopped; calls 1",
        search 4 "grp (pair G)"),
      (*pt_grp is used; simplifying its condition takes center_comm inside*)
      ("the condition of the first solution is simplified",
        "found: grp (pt G x) by pt_grp [cond x \<in> core G = x \<in> mon.carrier (grp.mon G)]; " ^
          "conditions [x \<in> mon.carrier (grp.mon G)]; calls 1",
        search 2 "grp (pt G x)"),
      ("stopped before a solution", "stopped; calls 0", search 0 "grp (pt G x)"),
      (*the selector Simpset proves cgrp (center G) inside, then reaches its bound of steps on
        spin: that call leaves nothing behind.  The whole tells three goals*)
      ("a call that reaches its bound of steps leaves the term as it is",
        "found: " ^ spinning,
        search 3 "grp (sub G (spin 0 (core G)))"),
      (*from two goals on the first solution is there; it leaves a condition, and a limit
        below three cuts the search short*)
      ("with two goals the search is cut short after its first solution",
        "found, cut short: " ^ spinning,
        search 2 "grp (sub G (spin 0 (core G)))"),
      ("with one goal less",
        "stopped; calls 1",
        search 1 "grp (sub G (spin 0 (core G)))"),
      (*To simplify the premise of lp_sub the selector Simpset needs cgrp (lp G), the goal
        itself: the search inside gives up, and the branch of lp_sub waits until lp_cyclic has
        solved the goal.  Then the search inside tries the goal itself; lp_cyclic leaves a
        condition, and on lp_sub the search inside that one gives up in turn; so the premise
        stays as written, and lp_sub gives a second solution that ties.  The first solution is
        there after three goals, the second after ten*)
      ("a search inside gives up on the goal that is under way",
        lp_both,
        search 10 "cgrp (lp G)"),
      ("stopped at the fourth goal, after the first solution",
        lp_first 1,
        search 3 "cgrp (lp G)"),
      ("stopped before the first solution",
        "stopped; calls 0",
        search 1 "cgrp (lp G)"),
      (*The same through two searches: for the premise of lr_sub the search inside needs
        cgrp (lq G), and for the premise of lq_sub the search inside that one needs cgrp (lr G).
        The innermost search gives up on the goal of the outermost one, and the middle one ends
        with it*)
      ("a search gives up on a goal two searches out",
        lr_both,
        search 16 "cgrp (lr G)"),
      ("stopped after the first solution",
        lr_first 2,
        search 5 "cgrp (lr G)"),
      (*pair2_grp, center_comm and g.  For the second premise the search inside uses lb_box;
        the search inside that one proves cgrp (center G) again, by center_comm: the outermost
        search has solved it, but a search takes no goal from another one, only a whole earlier
        search from the cache.  Then box_grp, whose premise grp G is discharged at the match.
        Then sub_grp and sub_central.  As for pair G, the solution by the goal of the form tells
        no goal of its own*)
      ("a search does not take what is solved two searches out",
        "found: grp (pair2 G) by pair2_grp [(cgrp (center G) by center_comm), " ^
          "(grp (sub G (bcore G)) by " ^ written "bcore G" ^ ")]; " ^
          "conditions [" ^ trivial ^ "]; calls 3",
        search 10 "grp (pair2 G)"),
      ("with one goal less the reading of the condition is stopped: it stays as written",
        "found, cut short: grp (pair2 G) by pair2_grp [(cgrp (center G) by center_comm), " ^
          "(grp (sub G (bcore G)) by " ^ as_written "bcore G" ^ ")]; " ^
          "conditions [bcore G \<subseteq> " ^ carrier ^ "]; calls 4",
        search 9 "grp (pair2 G)"),
      ("stopped before the first solution",
        "stopped; calls 2",
        search 6 "grp (pair2 G)"),
      (*pu_grp is unsafe: the distance is 1*)
      ("the condition of a first solution at a distance above 0 is simplified",
        "found: grp (pu G x) by pu_grp [cond x \<in> core G = x \<in> mon.carrier (grp.mon G)]; " ^
          "conditions [x \<in> mon.carrier (grp.mon G)]; calls 1",
        search 2 "grp (pu G x)"),
      (*To simplify the condition of pv_grp the procedure probing searches for cgrp (lp G) with
        conditions.  Stopped by the limit of the call, before its first solution or after it,
        it stops this search: the condition stays as written, and this search is cut short*)
      ("a search inside that is stopped before its first solution stops the one around",
        "found, cut short: grp (pv G x) by pv_grp [cond x \<in> pcore G]; " ^
          "conditions [x \<in> pcore G]; calls 0",
        search 2 "grp (pv G x)"),
      ("so does one that is stopped after its first solution",
        "found, cut short: grp (pv G x) by pv_grp [cond x \<in> pcore G]; " ^
          "conditions [x \<in> pcore G]; calls 3",
        search 7 "grp (pv G x)"),
      ("one that ends does not",
        "found: grp (pv G x) by pv_grp [cond x \<in> pcore G]; conditions [x \<in> pcore G]; calls 4",
        search 11 "grp (pv G x)"),
      (*A search inside goes on from the goal that started it, one step further: the rule
        center_comm, whose premise g discharges at the match, is used inside on a goal after 1
        step, where the top goal is after none; and on one at the distance 1 after 2 steps,
        where the premise of far_grp, an unsafe rule, is one leap out after 1 step.  Under the
        lower bound of each pair the goal that would start the search inside has reached the
        bound on the two together: the search is refused at its entrance, and the term stays
        as written.  Under the higher one it starts at the bound, where center_comm, a step
        without goals, still closes its goal*)
      ("the bound on distance and steps counts on inside",
        "found: grp (sub G (core G)) by sub_grp [cond core G \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [core G \<subseteq> mon.carrier (grp.mon G)]; calls 2",
        within 0 "grp (sub G (core G))"),
      ("one more is enough", in_sub, within 1 "grp (sub G (core G))"),
      ("the distance counts on too",
        "found: grp (far G) by far_grp [(grp (sub G (core G)) by sub_grp [" ^
          "cond core G \<subseteq> mon.carrier (grp.mon G)])]; conditions [core G \<subseteq> mon.carrier (grp.mon G)]; calls 2",
        within 2 "grp (far G)"),
      ("one more is enough there",
        "found: grp (far G) by far_grp [(grp (sub G (core G)) by " ^
          written "core G" ^ ")]; " ^
          "conditions [" ^ trivial ^ "]; calls 2",
        within 3 "grp (far G)"),
      (*The same through two searches.  The search inside for cgrp (lb2 G) starts after 1 step;
        the premise of lb2_boxc, an unsafe rule, is one leap out after 2 steps; the search
        inside that one, for cgrp (center G), starts there after 3 steps.  With the bound 3 it
        is refused at its entrance; boxc_grp wants core G simplified, so the search for
        cgrp (lb2 G) finds nothing, and the term stays as written.  With the bound 4 it starts
        at the bound, where center_comm still closes its goal*)
      ("a search inside a search inside goes on from that one",
        "found: grp (sub G (b2core G)) by sub_grp [cond b2core G \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [b2core G \<subseteq> mon.carrier (grp.mon G)]; calls 3",
        within 3 "grp (sub G (b2core G))"),
      ("one more is enough there too",
        "found: grp (sub G (b2core G)) by " ^ written "b2core G" ^
          "; conditions [" ^ trivial ^ "]; calls 3",
        within 4 "grp (sub G (b2core G))"),
      (*Goals are compared by their forms.  The top goal is written with law G and the premise
        of lqa_lav with lav G; both are la G to the selector Simpset.  No rule stands under
        the key of law, so the top goal is solved by the goal of its form alone.  For the premise of
        la_sub the search inside needs cgrp (lqa G); it uses lqa_lav and meets cgrp (lav G),
        the goal that is under way around it: it gives up there, at a goal that is not its top
        goal.  The rest is as with lp above*)
      ("a search gives up on a goal that is written otherwise around it",
        "found: cgrp (law G) by form [(cgrp (la G) by la_cyclic [" ^
          "cond cyclic (mon.carrier (grp.mon G))] " ^
          "| la_sub [(grp (sub G (acore G)) by sub_grp [" ^
          "cond acore G \<subseteq> mon.carrier (grp.mon G)])])]; " ^
          "conditions [cyclic (mon.carrier (grp.mon G)) \<or> acore G \<subseteq> mon.carrier (grp.mon G)]; calls 4",
        search 16 "cgrp (law G)"),
      ("with one goal less",
        "found, cut short: cgrp (law G) by form [(cgrp (la G) by la_cyclic [" ^
          "cond cyclic (mon.carrier (grp.mon G))])]; " ^
          "conditions [cyclic (mon.carrier (grp.mon G))]; calls 5",
        search 15 "cgrp (law G)"),
      (*paira_grp, center_comm and g; for the second premise the search inside uses lqc_cen and
        meets cgrp (cen G), which is cgrp (center G) to the selector Simpset: solved around, but
        not taken, so it proves it again by center_comm.  Then sub_grp and sub_central.  As for
        pair G, the solution by the goal of the form tells no goal of its own*)
      ("a search does not take what is solved around it and written otherwise",
        "found: grp (paira G) by paira_grp [(cgrp (center G) by center_comm), " ^
          "(grp (sub G (ccore G)) by " ^ written "ccore G" ^ ")]; " ^
          "conditions [" ^ trivial ^ "]; calls 2",
        search 10 "grp (paira G)"),
      ("with one goal less the reading of the condition is stopped: it stays as written",
        "found, cut short: grp (paira G) by paira_grp [(cgrp (center G) by center_comm), " ^
          "(grp (sub G (ccore G)) by " ^ as_written "ccore G" ^ ")]; " ^
          "conditions [ccore G \<subseteq> " ^ carrier ^ "]; calls 2",
        search 9 "grp (paira G)"),
      ("stopped before the first solution",
        "stopped; calls 1",
        search 6 "grp (paira G)"),
      (*pw_grp, at the distance 1.  To simplify its condition the procedure probing0 searches
        for grp (pt G (mon.one (grp.mon G))) with conditions: pt_grp, at the distance 0, and for its
        condition center_comm and g in a search inside.*)
      ("a search inside with conditions that ends",
        "found: grp (pw G x) by pw_grp [cond x \<in> p0core G]; conditions [x \<in> p0core G]; calls 1",
        search 3 "grp (pw G x)"),
      (*A search inside leaves aside the branch that meets a goal under way around it and goes
        on.  For the premise of lz_sub the search inside needs cgrp (lw G); the branch of lw_z
        meets the top goal and is left aside; lw_g and g prove it.  Then sub_grp and
        sub_central, their premise grp G discharged at the match: the two rules that leave
        conditions*)
      ("a search inside goes on beside a goal that is under way around it",
        "found: cgrp (lz G) by lz_sub [(grp (sub G (zcore G)) by " ^
          written "zcore G" ^ ")]; " ^
          "conditions [" ^ trivial ^ "]; calls 2",
        search 5 "cgrp (lz G)"),
      ("with one goal less the collecting ends before the condition is read",
        "found, cut short: cgrp (lz G) by lz_sub [(grp (sub G (zcore G)) by sub_grp " ^
          "[cond zcore G \<subseteq> " ^ carrier ^ "])]; " ^
          "conditions [zcore G \<subseteq> " ^ carrier ^ "]; calls 2",
        search 4 "cgrp (lz G)"),
      ("stopped before the first solution",
        "stopped; calls 1",
        search 3 "cgrp (lz G)"),
      (*A goal that another search of the call has proved is proved again.  The search inside
        proves grp (gprod I (\<lambda>i. center G)) for gcore, below its own parameter with the
        hypothesis i \<in> I: gprod_grp, center_comm and g.  This search uses gprod_grp on the goal
        as it is written, and meets that goal below its own parameter, with its own hypothesis
        i \<in> gcore I G as the rule writes it: it proves it the same way, below a second
        parameter named apart from the first, and its own theorem is made*)
      ("a goal that another search proved is proved again below a parameter",
        "grp (gprod (gcore I G) (\<lambda>j. gprod I (\<lambda>i. center G))) by gprod_grp " ^
          "[!!i_. i_ \<in> gcore I G ==> (grp (gprod I (\<lambda>i. center G)) by gprod_grp " ^
          "[!!ia_. ia_ \<in> I ==> (grp (center G) by center_comm)])] |- " ^
          "grp (gprod (gcore I G) (\<lambda>j. gprod I (\<lambda>i. center G))); calls 1",
        proving 7 "grp (gprod (gcore I G) (\<lambda>j. gprod I (\<lambda>i. center G)))"),
      ("the form of that goal",
        "grp (gprod (gcore I G) (\<lambda>j. gprod I (\<lambda>i. center G))) ~> " ^
          "grp (gprod I (\<lambda>j. gprod I (\<lambda>i. center G)))",
        S.forms ctxt (fn ctxt' =>
          S.search ctxt' NONE "grp (gprod (gcore I G) (\<lambda>j. gprod I (\<lambda>i. center G)))")),
      (*sub_grp on each of the two goals as they are written; each has a second solution that
        ties, by the goal of its form, and the conditions are the same.  The selector Simpset
        asks for cgrp (center G) where the goal is given its form, where the premise is, which
        is told twice, and where each of the two conditions is read; five calls, of which the
        first proves the fact and the others take it from the cache.  With thirteen goals the
        solution of the top goal by the goal of its form stays in what the search gives.
        That a search inside takes what an earlier one proved shows on tcore below*)
      ("sub_grp on two goals",
        "grp (sub (sub G (core G)) (core G)) by sub_grp " ^
          "[(grp (sub G (core G)) by " ^ written "core G" ^ "), " ^
          "cond core G \<subseteq> mon.carrier (grp.mon (sub G (core G))) = " ^
          carrier ^ " \<subseteq> mon.carrier (grp.mon (sub G (" ^ carrier ^ ")))] | form " ^
          "[(grp (sub (sub G (" ^ carrier ^ ")) (" ^ carrier ^ ")) by sub_grp " ^
          "[(grp (sub G (" ^ carrier ^ ")) by sub_grp [cond " ^ trivial ^ "]), " ^
          "cond " ^ carrier ^ " \<subseteq> mon.carrier (grp.mon (sub G (" ^ carrier ^ ")))])] |- " ^
          "\<lbrakk>" ^ trivial ^ "; " ^
          carrier ^ " \<subseteq> mon.carrier (grp.mon (sub G (" ^ carrier ^ ")))\<rbrakk> \<Longrightarrow> " ^
          "grp (sub (sub G (core G)) (core G)); calls 5",
        proving 13 "grp (sub (sub G (core G)) (core G))"),
      ("with one goal less the second condition stays as written",
        "grp (sub (sub G (core G)) (core G)) by sub_grp " ^
          "[(grp (sub G (core G)) by " ^ written "core G" ^ "), " ^
          "cond core G \<subseteq> mon.carrier (grp.mon (sub G (core G)))] |- " ^
          "\<lbrakk>" ^ trivial ^ "; core G \<subseteq> mon.carrier (grp.mon (sub G (core G)))\<rbrakk> \<Longrightarrow> " ^
          "grp (sub (sub G (core G)) (core G)); calls 5",
        proving 12 "grp (sub (sub G (core G)) (core G))"),
      ("stopped before the first solution",
        "stopped; calls 3",
        proving 10 "grp (sub (sub G (core G)) (core G))"),
      (*A goal that the call has proved is not taken where it is under way around.  This
        search has cgrp (sb G) under way, by sb_d and sb_f, when the search inside for
        cgrp (sq1 G), started on the branch of st_a, proves it by sb_f.  The search inside for
        cgrp (sq2 G), started below sb_d to give the premise of sd_box its form, then meets
        cgrp (sb G) under way around it, and gives up: the premise of sd_box is not given its
        form, and sb_f solves the goal*)
      ("a goal proved in the call is not taken where it is under way around",
        "found: cgrp (st G) by st_b [(cgrp (sb G) by sb_f [(grp (uf G 0) by uf_grp), " ^
          "(grp (uf G 1) by uf_grp), (grp (uf G 2) by uf_grp)])]; conditions []; calls 3",
        search 21 "cgrp (st G)"),
      ("the forms of its goals",
        "grp (boxn G (s1core G)) ~> grp (boxn G " ^ carrier_in_trace ^ ")",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE "cgrp (st G)")),
      (*This search has cgrp (ub G 0) under way, by ub_f, when the search inside for
        cgrp (uq G 0), started to give the premise of ua_0 its form, proves it.  The second
        premise of ut_a0 is that goal, not taken from the search inside: ut_b and ub_f give the
        solution.  Its least limit also pins that the step through value arguments comes after
        the others (CONCEPT_SKELETON_MATCHING_PLAN.md 2.3)*)
      ("a goal proved by a search inside is not taken while this search has it under way",
        "found: cgrp (ut G 0) by ut_b [(cgrp (ub G 0) by ub_f [(grp (uf G 0) by uf_grp), " ^
          "(grp (uf G 1) by uf_grp), (grp (uf G 2) by uf_grp)])]; conditions []; calls 1",
        search 13 "cgrp (ut G 0)"),
      ("the form of its goal",
        "grp (boxd G (u1core G 0)) ~> grp (boxd G " ^ carrier_in_trace ^ ")",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE "cgrp (ut G 0)")),
      (*the same where the goal under way stands above the one the search inside proves: ub_d
        has the premise grp (ud G), and ud_b has cgrp (ub G 1) again*)
      ("nor below the goal under way",
        "found: cgrp (ut G 1) by ut_b [(cgrp (ub G 1) by ub_f [(grp (uf G 0) by uf_grp), " ^
          "(grp (uf G 1) by uf_grp), (grp (uf G 2) by uf_grp)])]; conditions []; calls 1",
        search 17 "cgrp (ut G 1)"),
      (*lt_box; to simplify its premise the procedure probingx searches for cgrp (lx G) with
        conditions.  The branch of lx_t meets the top goal of this search and is left aside,
        its mark registered on that branch; lx_cyclic gives a first solution with a condition,
        simplified with center_comm inside.  A search with a first solution confirms none of
        the marks registered on its branches: it does not give up, and lt_box solves the goal
        through box_grp*)
      ("a search inside with conditions and a first solution does not give up",
        "found: cgrp (lt G) by lt_box [(grp (box G (xcore G)) by box_grp)]; conditions []; " ^
          "calls 1",
        search 1000 "cgrp (lt G)"),
      ("the same with its eight goals",
        "found: cgrp (lt G) by lt_box [(grp (box G (xcore G)) by box_grp)]; conditions []; " ^
          "calls 1",
        search 8 "cgrp (lt G)"),
      (*with one goal less the search inside is stopped, and the call is stopped*)
      ("a search inside that is stopped does not give up", "stopped; calls 1",
        search 7 "cgrp (lt G)"),
      (*with one goal less again the call is stopped before the procedure runs*)
      ("stopped before the search inside", "stopped; calls 0", search 6 "cgrp (lt G)"),
      (*lu_box; the procedure probingu searches for cgrp (lv G) with conditions.  The branch of
        lv_t meets the top goal and is left aside; the branch of lv_c goes on to cgrp (vq2 G).
        With five goals the search is stopped without a solution, and the stop comes first*)
      ("a search inside that is stopped after it left a goal aside does not give up",
        "stopped; calls 1", search 5 "cgrp (lu G)"),
      (*with one more that search ends with its first solution and does not give up: lu_box
        solves the goal*)
      ("with one more it ends with its solution",
        "found: cgrp (lu G) by lu_box [(grp (box G (ucore G)) by box_grp)]; conditions []; " ^
          "calls 1",
        search 6 "cgrp (lu G)"),
      (*lt4_t brings the top goal to cgrp (lt G); to simplify the premise of lt_box on it the
        procedure probingx searches, as above; lt4_c leaves a condition.  With nine goals the
        search of probingx ends with its first solution and does not give up: lt4_t solves the
        top goal through lt_box, without a condition.  With eight that search has run out when
        it ends, and the call is stopped*)
      ("a search inside that has run out stops the call",
        "stopped; calls 1", search 8 "cgrp (lt4 G)"),
      ("with one goal more the search inside ends with its solution",
        "found: cgrp (lt4 G) by lt4_t [(cgrp (lt G) by lt_box [(grp (box G (xcore G)) by " ^
          "box_grp)])]; conditions []; calls 1",
        search 9 "cgrp (lt4 G)"),
      (*the search inside for mon (pam.mon (grp.mon G) (core G')), where the condition of mcore_eq
        is read, uses the entry that pam_grp's moved view item has left under the key of pam.mon,
        the rule of the view on pam.grp G (core G') (26 of CONCEPT_DESIGN_B_REASONING.md); pam_grp
        proves its premise.  Nine goals: the goal; cgrp (center G') and grp G' where the condition
        is read; inside, its goal and the two once more where that goal is given its form, and the
        premise grp (pam.grp G (core G')) and the two once more where it is given its form, the
        fourth call.  center_comm is used three times where nothing proves grp G'.  box_grp solves
        the goal as it is written*)
      ("a search inside uses the entry of a rule of another member",
        "grp (box G (mcore G G')) by box_grp" ^
          " |- grp (box G (mcore G G')); calls 4",
        proving 9 "grp (box G (mcore G G'))"),
      ("the form of that goal",
        "grp (box G (mcore G G')) ~> grp (box G " ^ carrier_in_trace ^ ")",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE "grp (box G (mcore G G'))")),
      (*A fact proved where the simplifier has assumed a premise is taken only where that
        premise is assumed.  Under cgrp (center G') the search inside proves cgrp (lloc G G'):
        there core G' is mon.carrier (grp.mon G'), which lbox_grp wants.  For the second condition the
        premise is not assumed: the fact is not taken, and nothing proves it there.  Only
        ll1_grp leaves conditions*)
      ("a fact proved under a premise of the simplifier is not taken without the premise",
        "found: grp (ll1 G G' x) by ll1_grp [cond cgrp (center G') \<longrightarrow> x \<in> l1core G G' = " ^
          "cgrp (center G') \<longrightarrow> x \<in> mon.carrier (grp.mon G), cond x \<in> l1core G G']; " ^
          "conditions [cgrp (center G') \<longrightarrow> x \<in> mon.carrier (grp.mon G), x \<in> l1core G G']; calls 5",
        search 12 "grp (ll1 G G' x)"),
      ("stopped at the top goal",
        "stopped; calls 0",
        search 0 "grp (ll1 G G' x)"),
      ("its theorem assumes no more than the context",
        "grp (ll1 G G' x) by ll1_grp [cond cgrp (center G') \<longrightarrow> x \<in> l1core G G' = " ^
          "cgrp (center G') \<longrightarrow> x \<in> mon.carrier (grp.mon G), cond x \<in> l1core G G'] |- " ^
          "\<lbrakk>cgrp (center G') \<longrightarrow> x \<in> mon.carrier (grp.mon G); x \<in> l1core G G'\<rbrakk> \<Longrightarrow> " ^
          "grp (ll1 G G' x); calls 5",
        proving 9 "grp (ll1 G G' x)"),
      (*A fact proved where no premise is assumed is proved again where one is: the premises of
        the simplifier are in the key of the cache.  For the first condition cgrp (tcen G) is
        proved with tcen_comm, tick_grp and g; under cgrp (center G') once more: ticks 2*)
      ("a fact proved without a premise of the simplifier is proved again under one",
        "found: grp (ll2 G G' x) by ll2_grp [cond x \<in> tcore G = x \<in> mon.carrier (grp.mon G), " ^
          "cond cgrp (center G') \<longrightarrow> x \<in> tcore G = " ^
          "cgrp (center G') \<longrightarrow> x \<in> mon.carrier (grp.mon G)]; " ^
          "conditions [x \<in> mon.carrier (grp.mon G), cgrp (center G') \<longrightarrow> x \<in> mon.carrier (grp.mon G)]; " ^
          "calls 3; ticks 2",
        search 7 "grp (ll2 G G' x)"),
      (*Proved under the premise first, with tcen_comm, tick_grp and g; then without it, where
        it is proved again and kept in the cache; the third condition takes it there: ticks 2*)
      ("a fact proved under a premise is proved once more without it",
        "found: grp (ll3 G G' x y) by ll3_grp [cond cgrp (center G') \<longrightarrow> x \<in> tcore G = " ^
          "cgrp (center G') \<longrightarrow> x \<in> mon.carrier (grp.mon G), cond x \<in> tcore G = x \<in> mon.carrier (grp.mon G), " ^
          "cond y \<in> tcore G = y \<in> mon.carrier (grp.mon G)]; " ^
          "conditions [cgrp (center G') \<longrightarrow> x \<in> mon.carrier (grp.mon G), x \<in> mon.carrier (grp.mon G), " ^
          "y \<in> mon.carrier (grp.mon G)]; calls 4; ticks 2",
        search 9 "grp (ll3 G G' x y)"),
      (*Three searches.  For the premise of vt_h the search inside, L, proves cgrp (vs G 0) by
        vs_0, from cgrp (vp G 0) and cgrp (vi G 0).  On the branch of vp_i, for the premise of
        vi_g the search inside L, N, wants cgrp (vr G 0): vr_t meets the top goal of this
        search and vr_p meets cgrp (vp G 0), under way in L; N gives up with both marks.  L
        takes its own: the branch waits for cgrp (vp G 0), which vp_q0, vh_q and vq_g solve; then
        the premise of vi_g is simplified again, N proves cgrp (vp G 0) again by those three
        rules, and L ends.  The premise of vt_h becomes the goal that L has proved for vi_g.
        Nineteen goals: inside L, box_grp solves the premise of vi_g, grp (box G (v2core G 0)),
        as it is written, without conditions, and the branch that takes it through the goal of
        its form is dropped: grp (box G (mon.carrier (grp.mon G))) is told once less; this
        search still tells it as the form of the premise of vt_h*)
      ("a search waits for its own goal among the marks of a give-up",
        "found: cgrp (vt G 0) by vt_h [(grp (box G (vcore G 0)) by box_grp" ^
          ")]; conditions []; calls 3",
        search 19 "cgrp (vt G 0)"),
      (*box_grp solves the premise of vt_h as it is written; that L has ended and the premise
        was given its form shows in the trace.  Only the outermost search traces: the goals of
        L are not shown*)
      ("the forms of its goals",
        "grp (box G (vcore G 0)) ~> grp (box G " ^ carrier_in_trace ^ ")",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE "cgrp (vt G 0)")),
      ("its theorem",
        "cgrp (vt G 0) by vt_h [(grp (box G (vcore G 0)) by box_grp" ^
          ")] |- cgrp (vt G 0); calls 3",
        proving 19 "cgrp (vt G 0)"),
      (*The same where vs_1 has a third premise that nothing proves: L finds nothing.  The mark
        of the top goal that L kept for the premise of vi_g went when that premise was
        simplified again: L does not give up, and the premise of vt_h stays as written.
        Twenty goals: as there, N proves cgrp (vp G 1) again, and inside L the branch that takes
        the premise of vi_g through the goal of its form is dropped, and that goal is not told;
        the matching at structure positions (CONCEPT_SKELETON_MATCHING_PLAN.md 2) tells one more*)
      ("the marks of a goal go when it is told",
        "found: cgrp (vt G 1) by vt_h [(grp (box G (vcore G 1)) by box_grp" ^
          ")]; conditions []; calls 3",
        search 21 "cgrp (vt G 1)"),
      (*the line of the premise of vi_g is one of L, which does not trace*)
      ("there the premise of vt_h has no other form", "",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE "cgrp (vt G 1)")),
      (*Where cgrp (vp G 2) has no other rule, L ends while the premise of vi_g still waits,
        with the mark of cgrp (vt G 2): L gives up, and the branch of vt_h waits.  vt_q2 and
        vq_g solve cgrp (vt G 2).  While ties are collected the premise of vt_h is simplified
        again: L once more, and N in it proves cgrp (vt G 2) itself; on its branch of vt_h a
        search for cgrp (vs G 2) starts and gives up on L, and vt_q2 and vq_g solve the goal:
        five calls.  Only vz_t leaves a condition.  A solution of a goal already solved without
        conditions is not recorded, and the branch of vt_h is dropped once its premise has been
        told again: the steps of that premise are not made, so the goal of its form is not told.
        23 goals, and two more that the matching at structure positions tells*)
      ("a search gives up for a goal that still waits when it ends",
        "found: cgrp (vz G) by vz_t [(cgrp (vt G 2) by vt_q2 [(cgrp (vq G) by vq_g" ^
          ")]), cond cyclic (mon.carrier (grp.mon G))]; " ^
          "conditions [cyclic (mon.carrier (grp.mon G))]; calls 5",
        search 25 "cgrp (vz G)"),
      ("stopped one goal before the first solution",
        "stopped; calls 2",
        search 10 "cgrp (vz G)"),
      (*For the premise of wt_h the search inside, L, wants cgrp (ws G), by ws_p and wp_g; for
        the premise of wp_g the procedure probingz searches for cgrp (wx G) with conditions.  The
        branch of wx_t meets cgrp (wt G), under way in this search, and is left aside, its mark
        registered on that branch; wx_c gives a first solution, and to simplify its condition
        the search inside wants cgrp (wy G): wy_p meets cgrp (wp G), under way in L, and that
        search gives up.  The give-up goes through the search for cgrp (wx G) with the mark of
        cgrp (wp G) alone: that search has a first solution, so the mark of cgrp (wt G) is never
        confirmed and does not count.  The mark of cgrp (wp G) is L's own, which L drops: L does
        not give up for it, and wt_q and vq_g solve the goal: two calls; eleven goals suffice,
        ten do not.  The pair also carries the case that was here before: the goals of a
        search that gives up stay counted.  The search for cgrp (wy G) still gives up, and
        dropping its goals would move the bound at which the search is stopped*)
      ("a give-up that goes through a search with a first solution takes only the marks that count",
        "found: cgrp (wz G) by wz_t [(cgrp (wt G) by wt_q [(cgrp (vq G) by vq_g" ^
          ")]), cond cyclic (mon.carrier (grp.mon G))]; " ^
          "conditions [cyclic (mon.carrier (grp.mon G))]; calls 2",
        search 11 "cgrp (wz G)"),
      ("with one goal less it is stopped", "stopped; calls 2", search 10 "cgrp (wz G)"),
      (*lt2_box; the search inside for cgrp (lx2 G) leaves the branch of lx2_t aside, which
        meets the top goal, and goes on with lx2_q and vq_g; then box_grp*)
      ("a search inside goes on after it left a goal aside",
        "found: cgrp (lt2 G) by lt2_box [(grp (box G (x2core G)) " ^
          "by box_grp)]; conditions []; calls 1",
        search 5 "cgrp (lt2 G)"),
      ("the form of its premise",
        "grp (box G (x2core G)) ~> grp (box G " ^ carrier_in_trace ^ ")",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE "cgrp (lt2 G)")),
      (*kz_a; cgrp (ka G) by ka_b and ka_q; cgrp (kb G) by kb_p.  For the premise of kb_p the
        search inside wants cgrp (kx G), whose two rules meet cgrp (ka G) and cgrp (kb G), both
        under way on that branch: it gives up with both marks, and the branch waits for the
        innermost of them, cgrp (kb G).  ka_q and vq_g solve cgrp (ka G); nothing else
        solves cgrp (kb G), so the branch is not taken up again while ties are collected: one
        call.  Only kz_a leaves a condition*)
      ("a branch waits for the innermost of the goals of its search among the marks",
        "found: cgrp (kz G) by kz_a [(cgrp (ka G) by ka_q [(cgrp (vq G) by vq_g" ^
          ")]), cond cyclic (mon.carrier (grp.mon G))]; " ^
          "conditions [cyclic (mon.carrier (grp.mon G))]; calls 1",
        search 8 "cgrp (kz G)"),
      ("with one goal less",
        "stopped; calls 1",
        search 7 "cgrp (kz G)"),
      (*A goal that is told again and gives up again keeps the marks of that give-up only.
        et_h; for its premise the search inside, L, wants cgrp (es G): es_k, then ek_p, whose
        second premise nothing proves, then ep_g and ep_q.  For the premise of ep_g the search
        inside L, N, wants cgrp (er G).  Its three rules meet cgrp (ey G), whose rule ey_t
        meets the top goal of this search while ey_g proves it; cgrp (ep G), under way in
        L; and cgrp (ek G), under way in L further out.  N gives up with the three marks; L
        keeps that of the top goal and waits for cgrp (ep G), which ep_q and vq_g solve.
        Told again, N proves cgrp (ey G) and cgrp (ep G) itself, ep_g starting a search for
        cgrp (er G) that gives up on N, and N gives up with the mark of cgrp (ek G) alone: L
        waits for it in vain and ends without a mark of this search, so it does not give up,
        and the premise of et_h stays as written.  Four calls*)
      ("the marks of a goal are those of its last give-up",
        "found: cgrp (et G) by et_h [(grp (box G (ecore G)) by box_grp" ^
          ")]; conditions []; calls 4",
        search 23 "cgrp (et G)"),
      (*gprod_grp gives its premise a parameter i, and the structure of that premise is
        rewritten under Q i, which names the parameter.  The search inside for the condition of
        hcore uses gprod_grp too and gives its own parameter another name: Q i does not close
        the condition of q2core for it, and it finds nothing.  The form of the top goal has
        started that search once before, under Q of the simplifier's own variable: two calls*)
      ("a search inside names its parameter apart from a premise of the simplifier",
        "found: grp (gprod I (\<lambda>i. box G {y. Q i \<longrightarrow> y \<in> hcore G I})) by gprod_grp " ^
          "[!!i_. i_ \<in> I ==> (grp (box G {y. Q i_ \<longrightarrow> y \<in> hcore G I}) by box_grp" ^
          ")]; conditions []; calls 2",
        search 8 "grp (gprod I (\<lambda>i. box G {y. Q i \<longrightarrow> y \<in> hcore G I}))"),
      (*box_grp twice, so three goals.  The selector Simpset asks for cgrp (tcen G) where each
        of them is given its form, once, however often tcore G stands there: the first search
        inside proves it by tcen_comm, whose premise on tick G is given its form once; the
        others take it from the cache*)
      ("a fact needed three times in one call is proved once",
        "grp (box (box (box G (tcore G)) (tcore G)) (tcore G)) by box_grp " ^
          "[(grp (box (box G (tcore G)) (tcore G)) by box_grp " ^
          "[(grp (box G (tcore G)) by box_grp)])] |- " ^
          "grp (box (box (box G (tcore G)) (tcore G)) (tcore G)); calls 3; ticks 1",
        proving 12 "grp (box (box (box G (tcore G)) (tcore G)) (tcore G))"),
      (*For the first premise of tpair_grp the selector Simpset proves cgrp (tcen G) inside and
        then reaches its bound of steps on spin.  The search inside had ended before, with room
        on that bound, and is kept in the cache: for the second premise it is taken there*)
      ("what a search inside proved before its call reached its bound of steps stays",
        "grp (tpair G) by tpair_grp [(grp (box G (spin 0 (tcore G))) by box_grp" ^
          "), (grp (box G (tcore G)) by box_grp" ^
          ")] |- grp (tpair G); calls 2; ticks 1",
        proving 7 "grp (tpair G)"),
      (*To give the goal its form the procedure probing searches for cgrp (lp G); then the
        selector Simpset reaches its bound of steps on spin: that call gives nothing, and the
        goals told in it stay counted.  The condition is simplified in the same way.  The whole
        tells 21 goals.  From 11 on the search has its first solution, at the distance 0, which
        leaves a condition.  Up to 19 the limit stops the reading of that condition, which
        stays as written anyway; with 20 the reading ends, and the limit stops the search for
        solutions that tie, which tells one goal more.  In both cases the search is cut short
        and says so*)
      ("the goals told in a call that reaches its bound of steps stay counted",
        "found: grp (sub G (spin 0 (pcore G))) by sub_grp [" ^
          "cond spin 0 (pcore G) \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [spin 0 (pcore G) \<subseteq> mon.carrier (grp.mon G)]; calls 4",
        search 21 "grp (sub G (spin 0 (pcore G)))"),
      ("with 20 the search for solutions that tie is cut short",
        "found, cut short: grp (sub G (spin 0 (pcore G))) by sub_grp [" ^
          "cond spin 0 (pcore G) \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [spin 0 (pcore G) \<subseteq> mon.carrier (grp.mon G)]; calls 8",
        search 20 "grp (sub G (spin 0 (pcore G)))"),
      ("with 11 the search is cut short after its first solution",
        "found, cut short: grp (sub G (spin 0 (pcore G))) by sub_grp [" ^
          "cond spin 0 (pcore G) \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [spin 0 (pcore G) \<subseteq> mon.carrier (grp.mon G)]; calls 4",
        search 11 "grp (sub G (spin 0 (pcore G)))"),
      ("with one less the search of probing is stopped", "stopped; calls 5",
        search 10 "grp (sub G (spin 0 (pcore G)))"),
      (*pv_grp; the search of probing is stopped while the condition of the only solution
        wanted is simplified: it stays as written, and nothing is cut short*)
      ("stopped while the condition of the only solution wanted is simplified",
        "found: grp (pv G x) by pv_grp [cond x \<in> pcore G]; conditions [x \<in> pcore G]; calls 0",
        limited1 2 "grp (pv G x)"),
      (*qw_grp, at the distance 1.  To simplify its condition the procedure probing4 searches for
        grp (qz G (mon.one (grp.mon G))) with conditions: qz_grp, safe, at the distance 0, and to simplify
        its condition the procedure probing searches for cgrp (lp G)*)
      ("a search inside that is stopped while its first solution is simplified stops the one around",
        "found, cut short: grp (qw G x) by qw_grp [cond x \<in> q4core G]; " ^
          "conditions [x \<in> q4core G]; calls 0",
        search 3 "grp (qw G x)"),
      ("the same where the limit suffices",
        "found: grp (qw G x) by qw_grp [cond x \<in> q4core G]; conditions [x \<in> q4core G]; calls 4",
        search 12 "grp (qw G x)"),
      (*the bound on the steps of a run of the selector Simpset is the option
        concept_selector_simp_step_limit: with no step allowed the equation of core G is not
        applied*)
      ("a run of the selector Simpset under the option lowered to 0",
        "found: grp (sub G (core G)) by sub_grp [cond core G \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [core G \<subseteq> mon.carrier (grp.mon G)]; calls 2",
        (calls := 0; ticks := 0;
         S.search (Config.put Concept_Type.selector_simp_step_limit 0 ctxt) NONE
           "grp (sub G (core G))" ^ counts ()))]
  \<close>
  show ?thesis ..
qed

text \<open>In the context of a theory, a goal with a schematic variable: what the first search
  inside proves with that variable, by yc_cgrp, tick_grp and G0_grp, the second one takes from
  the cache, and the theorem is made.\<close>

ML \<open>
  val _ = S.expect
   [("a fact with a schematic variable is proved once in a call",
      "grp (box (box G0 (ycore G0 ?y)) (ycore G0 ?y)) by box_grp " ^
        "[(grp (box G0 (ycore G0 ?y)) by box_grp)] |- " ^
        "grp (box (box G0 (ycore G0 ?y)) (ycore G0 ?y)); calls 2; ticks 1",
      proving \<^context> 7 "grp (box (box (G0 :: 'a grp) (ycore G0 ?y)) (ycore G0 ?y))"),
    ("the forms of that goal and of the premise of box_grp",
      "grp (box (box G0 (ycore G0 ?y)) (ycore G0 ?y)) ~> " ^
        "grp (box (box G0 carrier\<^bsub>G0\<^esub>) carrier\<^bsub>G0\<^esub>); " ^
        "grp (box G0 (ycore G0 ?y)) ~> grp (box G0 carrier\<^bsub>G0\<^esub>)",
      S.forms \<^context> (fn ctxt' =>
        S.search ctxt' NONE "grp (box (box (G0 :: 'a grp) (ycore G0 ?y)) (ycore G0 ?y))")),
    (*foo_grp leaves a variable in two premises.  This search proves cgrp (yc G0 ?y) with the
      variable.  The form of the second premise is made with the variable fixed, so the search
      inside meets cgrp (yc G0 y) with a free variable, another proposition: it uses yc_cgrp
      again, and proves its premise grp (tick G0) again, though this search has proved it:
      tick G0 is given its form twice*)
    ("a fact with a variable that a rule leaves is not shared where the variable is fixed",
      "grp (foo G0) by foo_grp [(cgrp (yc G0 ?y) by yc_cgrp [(grp (tick G0) by tick_grp" ^
        ")]), (grp (box G0 (ycore G0 ?y)) " ^
        "by box_grp)] |- grp (foo G0); " ^
        "calls 1; ticks 2",
      proving \<^context> 8 "grp (foo (G0 :: 'a grp))")];
\<close>

end
