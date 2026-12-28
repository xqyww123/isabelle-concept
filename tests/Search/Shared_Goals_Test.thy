(*  Title:      Shared_Goals_Test.thy

A goal that several goals need stands in a derivation once, under one number, and the walk that
makes the theorem of tidy takes it up once where the facts in hand allow it.
*)

theory Shared_Goals_Test
  imports Closing_Test
begin

text \<open>Families of rules with a size: a goal needs the next level in more than one place, so that
  what goes through the derivation as a tree does twice the work with each level more.  Checked
  is no time, but how many goals the walk takes up (Concept_Search.count_walked_for_tests),
  beside the number of goals of the derivation.

  The size is that of the structure of a goal: up X is one level above X, and at the last one,
  low X, the goal needs m X.  m fr is a rule without conditions, m cd one with the condition
  cP, m ce one with cQ.

  A rule is marked ! only where it is an equivalence, that is, where its conclusion gives its
  premises, as where no other rule concludes the goal, or only one with premises that say the
  same.\<close>

concept 'a m = carrier :: "'a set" + one :: 'a
  + assumes unit: "one \<in> carrier"

axiomatization up :: "'a m \<Rightarrow> 'a m" and low :: "'a m \<Rightarrow> 'a m" and fr :: "'a m" and cd :: "'a m"
    and ce :: "'a m" and cP :: bool and cQ :: bool and cH :: bool
  where fr_m: "m fr"
    and cd_m: "cP \<Longrightarrow> m cd"
    and ce_m: "cQ \<Longrightarrow> m ce"

declare fr_m [concept_intro!] and cd_m [concept_intro!] and ce_m [concept_intro!]

text \<open>da needs da and db of the next level, and db needs that da too.  fb needs the next two
  levels.  ka needs the next level under cP or under cQ; either rule puts the next level one
  farther, so a chain of n levels has the distance n * (n + 1) / 2.\<close>

axiomatization da :: "'a m \<Rightarrow> 'a m" and db :: "'a m \<Rightarrow> 'a m" and fb :: "'a m \<Rightarrow> 'a m"
    and ka :: "'a m \<Rightarrow> 'a m"
  where da_up: "m (da X) \<Longrightarrow> m (db X) \<Longrightarrow> m (da (up X))"
    and db_da: "m (da X) \<Longrightarrow> m (db X)"
    and da_low: "m X \<Longrightarrow> m (da (low X))"
    and fb_up: "m (fb (up X)) \<Longrightarrow> m (fb X) \<Longrightarrow> m (fb (up (up X)))"
    and fb_up_low: "m X \<Longrightarrow> m (fb (up (low X)))"
    and fb_low: "m X \<Longrightarrow> m (fb (low X))"
    and ka_P: "cP \<Longrightarrow> m (ka X) \<Longrightarrow> m (ka (up X))"
    and ka_Q: "cQ \<Longrightarrow> m (ka X) \<Longrightarrow> m (ka (up X))"
    and ka_low: "m X \<Longrightarrow> m (ka (low X))"

declare da_up [concept_intro!] and db_da [concept_intro!] and da_low [concept_intro!]
  and fb_up [concept_intro!] and fb_up_low [concept_intro!] and fb_low [concept_intro!]
  and ka_low [concept_intro!]
declare ka_P [concept_intro] and ka_Q [concept_intro]

text \<open>As da and db, with every premise under a wrapper: a parameter; a hypothesis; a parameter in a
  set; two parameters with two hypotheses; a parameter in a set of its own at each level.  ha
  needs the next level under a hypothesis of the level, and through hb without it.\<close>

axiomatization xa :: "'a m \<Rightarrow> 'a m" and xb :: "'a m \<Rightarrow> 'a m"
    and ya :: "'a m \<Rightarrow> 'a m" and yb :: "'a m \<Rightarrow> 'a m"
    and ia :: "nat set \<Rightarrow> 'a m \<Rightarrow> 'a m" and ib :: "nat set \<Rightarrow> 'a m \<Rightarrow> 'a m"
    and wa :: "nat set \<Rightarrow> 'a m \<Rightarrow> 'a m" and wb :: "nat set \<Rightarrow> 'a m \<Rightarrow> 'a m"
    and ja :: "'a m \<Rightarrow> 'a m" and jb :: "'a m \<Rightarrow> 'a m" and js :: "'a m \<Rightarrow> nat set"
    and ha :: "'a m \<Rightarrow> 'a m" and hb :: "'a m \<Rightarrow> 'a m" and hc :: "'a m \<Rightarrow> bool"
  where xa_up: "(\<And>x::nat. m (xa X)) \<Longrightarrow> (\<And>x::nat. m (xb X)) \<Longrightarrow> m (xa (up X))"
    and xb_xa: "(\<And>x::nat. m (xa X)) \<Longrightarrow> m (xb X)"
    and xa_low: "m X \<Longrightarrow> m (xa (low X))"
    and ya_up: "(cH \<Longrightarrow> m (ya X)) \<Longrightarrow> (cH \<Longrightarrow> m (yb X)) \<Longrightarrow> m (ya (up X))"
    and yb_ya: "(cH \<Longrightarrow> m (ya X)) \<Longrightarrow> m (yb X)"
    and ya_low: "m X \<Longrightarrow> m (ya (low X))"
    and ia_up:
      "(\<And>x. x \<in> I \<Longrightarrow> m (ia I X)) \<Longrightarrow> (\<And>x. x \<in> I \<Longrightarrow> m (ib I X)) \<Longrightarrow> m (ia I (up X))"
    and ib_ia: "(\<And>x. x \<in> I \<Longrightarrow> m (ia I X)) \<Longrightarrow> m (ib I X)"
    and ia_low: "m X \<Longrightarrow> m (ia I (low X))"
    and wa_up:
      "(\<And>x y. x \<in> I \<Longrightarrow> y < x \<Longrightarrow> m (wa I X)) \<Longrightarrow> (\<And>x y. x \<in> I \<Longrightarrow> y < x \<Longrightarrow> m (wb I X)) \<Longrightarrow>
        m (wa I (up X))"
    and wb_wa: "(\<And>x y. x \<in> I \<Longrightarrow> y < x \<Longrightarrow> m (wa I X)) \<Longrightarrow> m (wb I X)"
    and wa_low: "m X \<Longrightarrow> m (wa I (low X))"
    and ja_up:
      "(\<And>x. x \<in> js X \<Longrightarrow> m (ja X)) \<Longrightarrow> (\<And>x. x \<in> js X \<Longrightarrow> m (jb X)) \<Longrightarrow> m (ja (up X))"
    and jb_ja: "(\<And>x. x \<in> js X \<Longrightarrow> m (ja X)) \<Longrightarrow> m (jb X)"
    and ja_low: "m X \<Longrightarrow> m (ja (low X))"
    and ha_up: "(hc X \<Longrightarrow> m (ha X)) \<Longrightarrow> m (hb X) \<Longrightarrow> m (ha (up X))"
    and hb_ha: "m (ha X) \<Longrightarrow> m (hb X)"
    and ha_low: "m X \<Longrightarrow> m (ha (low X))"

declare xa_up [concept_intro!] and xb_xa [concept_intro!] and xa_low [concept_intro!]
  and ya_up [concept_intro!] and yb_ya [concept_intro!] and ya_low [concept_intro!]
  and ia_up [concept_intro!] and ib_ia [concept_intro!] and ia_low [concept_intro!]
  and wa_up [concept_intro!] and wb_wa [concept_intro!] and wa_low [concept_intro!]
  and ja_up [concept_intro!] and jb_ja [concept_intro!] and ja_low [concept_intro!]
  and ha_up [concept_intro!] and hb_ha [concept_intro!] and ha_low [concept_intro!]

text \<open>Solutions that tie, along two chains.  ga is solved by gp or by gq, under a parameter x, and
  both need ga of the next level and m (rs Z x), which leaves cr x where Z is cd and nothing
  where Z is fr.  gt is solved by such a chain, whose last level needs cP, or by the longer one
  of la, lb and lc, whose last level needs cQ.  So the first chain comes first, and it fails
  where only cQ is in hand.  oa, op, oq and ot: the same under a parameter in a set, of which the
  goals do not speak.  ea, es, ep, eq and et: ep and eq need m (rs cd x) too.  Both solve es, so
  they stand under one parameter; under one of its own for each, the search would make what is
  below anew for each, twice as much with every level.

  The two chains tie, for at each level the one of la needs m W, which leaves what a level of the
  other leaves: W is rr Z, which needs m (rs Z x) for every x; or ri I, which needs m (rs cd x)
  for every x in I; or fr, where a level leaves nothing.\<close>

axiomatization cr :: "nat \<Rightarrow> bool" and rs :: "'a m \<Rightarrow> nat \<Rightarrow> 'a m"
    and rr :: "'a m \<Rightarrow> 'a m" and ri :: "nat set \<Rightarrow> 'a m"
    and la :: "'a m \<Rightarrow> 'a m \<Rightarrow> 'a m" and lb :: "'a m \<Rightarrow> 'a m \<Rightarrow> 'a m" and lc :: "'a m \<Rightarrow> 'a m \<Rightarrow> 'a m"
    and ga :: "'a m \<Rightarrow> 'a m \<Rightarrow> 'a m" and gt :: "'a m \<Rightarrow> 'a m \<Rightarrow> 'a m \<Rightarrow> 'a m"
    and gp :: "'a m \<Rightarrow> nat \<Rightarrow> 'a m \<Rightarrow> 'a m" and gq :: "'a m \<Rightarrow> nat \<Rightarrow> 'a m \<Rightarrow> 'a m"
    and oa :: "nat set \<Rightarrow> 'a m \<Rightarrow> 'a m" and ot :: "nat set \<Rightarrow> 'a m \<Rightarrow> 'a m \<Rightarrow> 'a m"
    and op :: "nat set \<Rightarrow> 'a m \<Rightarrow> 'a m" and oq :: "nat set \<Rightarrow> 'a m \<Rightarrow> 'a m"
    and ea :: "nat set \<Rightarrow> 'a m \<Rightarrow> 'a m" and et :: "nat set \<Rightarrow> 'a m \<Rightarrow> 'a m \<Rightarrow> 'a m"
    and es :: "nat set \<Rightarrow> nat \<Rightarrow> 'a m \<Rightarrow> 'a m"
    and ep :: "nat set \<Rightarrow> nat \<Rightarrow> 'a m \<Rightarrow> 'a m" and eq :: "nat set \<Rightarrow> nat \<Rightarrow> 'a m \<Rightarrow> 'a m"
  where rs_fr: "m (rs fr x)"
    and rs_cd: "cr x \<Longrightarrow> m (rs cd x)"
    and rr_rs: "(\<And>x. m (rs Z x)) \<Longrightarrow> m (rr Z)"
    and ri_rs: "(\<And>x. x \<in> I \<Longrightarrow> m (rs (cd :: 'a m) x)) \<Longrightarrow> m (ri I :: 'a m)"
    and la_lb: "m W \<Longrightarrow> m (lb W X) \<Longrightarrow> m (la W (up X))"
    and lb_lc: "m (lc W X) \<Longrightarrow> m (lb W X)"
    and lc_la: "m (la W X) \<Longrightarrow> m (lc W X)"
    and la_low: "m X \<Longrightarrow> m (la W (low X))"
    and ga_gp: "(\<And>x. m (gp Z x X)) \<Longrightarrow> m (ga Z (up X))"
    and ga_gq: "(\<And>x. m (gq Z x X)) \<Longrightarrow> m (ga Z (up X))"
    and gp_ga: "m (ga Z X) \<Longrightarrow> m (rs Z x) \<Longrightarrow> m (gp Z x X)"
    and gq_ga: "m (ga Z X) \<Longrightarrow> m (rs Z x) \<Longrightarrow> m (gq Z x X)"
    and ga_low: "m X \<Longrightarrow> m (ga Z (low X))"
    and gt_ga: "m (ga Z X) \<Longrightarrow> m (gt Z X Y)"
    and gt_la: "m (la (rr Z) Y) \<Longrightarrow> m (gt Z X Y)"
    and oa_op: "(\<And>x. x \<in> I \<Longrightarrow> m (op I X)) \<Longrightarrow> m (oa I (up X))"
    and oa_oq: "(\<And>x. x \<in> I \<Longrightarrow> m (oq I X)) \<Longrightarrow> m (oa I (up X))"
    and op_oa: "m (oa I X) \<Longrightarrow> m (op I X)"
    and oq_oa: "m (oa I X) \<Longrightarrow> m (oq I X)"
    and oa_low: "m X \<Longrightarrow> m (oa I (low X))"
    and ot_oa: "m (oa I X) \<Longrightarrow> m (ot I X Y)"
    and ot_la: "m (la fr Y) \<Longrightarrow> m (ot I X Y)"
    and ea_es: "(\<And>x. x \<in> I \<Longrightarrow> m (es I x X)) \<Longrightarrow> m (ea I (up X))"
    and es_ep: "m (ep I x X) \<Longrightarrow> m (es I x X)"
    and es_eq: "m (eq I x X) \<Longrightarrow> m (es I x X)"
    and ep_ea: "m (ea I X) \<Longrightarrow> m (rs (cd :: 'a m) x) \<Longrightarrow> m (ep I x (X :: 'a m))"
    and eq_ea: "m (ea I X) \<Longrightarrow> m (rs (cd :: 'a m) x) \<Longrightarrow> m (eq I x (X :: 'a m))"
    and ea_low: "m X \<Longrightarrow> m (ea I (low X))"
    and et_ea: "m (ea I X) \<Longrightarrow> m (et I X Y)"
    and et_la: "m (la (ri I) Y) \<Longrightarrow> m (et I X Y)"

declare rs_fr [concept_intro!] and rs_cd [concept_intro!]
  and rr_rs [concept_intro!] and ri_rs [concept_intro!]
  and la_lb [concept_intro!] and lb_lc [concept_intro!] and lc_la [concept_intro!]
  and la_low [concept_intro!]
  and ga_gp [concept_intro!] and ga_gq [concept_intro!] and gp_ga [concept_intro!]
  and gq_ga [concept_intro!] and ga_low [concept_intro!]
  and oa_op [concept_intro!] and oa_oq [concept_intro!] and op_oa [concept_intro!]
  and oq_oa [concept_intro!] and oa_low [concept_intro!]
  and ea_es [concept_intro!] and es_ep [concept_intro!] and es_eq [concept_intro!]
  and ep_ea [concept_intro!] and eq_ea [concept_intro!] and ea_low [concept_intro!]
declare gt_ga [concept_intro] and gt_la [concept_intro] and ot_oa [concept_intro]
  and ot_la [concept_intro] and et_ea [concept_intro] and et_la [concept_intro]

text \<open>st is solved by a chain, whose last level needs cP, and qb, or by the longer one of la, whose
  last level, qc, needs cQ and qb.  qb needs eight goals, each under cC or under cD.  So under
  each choice of eight branches the first chain fails and the second is made.  su needs st under a
  wrapper, and below another one through sv: there the disjunctions are read at an opening that
  is not their own, and st takes them apart.\<close>

axiomatization cC :: "nat \<Rightarrow> bool" and cD :: "nat \<Rightarrow> bool" and qa :: "nat \<Rightarrow> 'a m" and qb :: "'a m"
    and qc :: "'a m" and sa :: "'a m \<Rightarrow> 'a m" and st :: "'a m \<Rightarrow> 'a m \<Rightarrow> 'a m"
    and sv :: "'a m \<Rightarrow> 'a m \<Rightarrow> 'a m" and su :: "'a m \<Rightarrow> 'a m \<Rightarrow> 'a m"
  where qa_C: "cC i \<Longrightarrow> m (qa i)"
    and qa_D: "cD i \<Longrightarrow> m (qa i)"
    and qb_qa: "m (qa 1 :: 'a m) \<Longrightarrow> m (qa 2 :: 'a m) \<Longrightarrow> m (qa 3 :: 'a m) \<Longrightarrow> m (qa 4 :: 'a m) \<Longrightarrow>
      m (qa 5 :: 'a m) \<Longrightarrow> m (qa 6 :: 'a m) \<Longrightarrow> m (qa 7 :: 'a m) \<Longrightarrow> m (qa 8 :: 'a m) \<Longrightarrow> m (qb :: 'a m)"
    and qc_qb: "cQ \<Longrightarrow> m (qb :: 'a m) \<Longrightarrow> m (qc :: 'a m)"
    and sa_up: "m (sa X) \<Longrightarrow> m (sa (up X))"
    and sa_low: "m X \<Longrightarrow> m (sa (low X))"
    and st_sa: "m (sa X) \<Longrightarrow> m (qb :: 'a m) \<Longrightarrow> m (st X (Y :: 'a m))"
    and st_la: "m (la fr Y) \<Longrightarrow> m (st X Y)"
    and sv_st: "m (st X Y) \<Longrightarrow> m (sv X Y)"
    and su_both: "(\<And>x::nat. m (st X Y)) \<Longrightarrow> (\<And>x::nat. m (sv X Y)) \<Longrightarrow> m (su X Y)"

declare qb_qa [concept_intro!] and qc_qb [concept_intro!]
  and sa_up [concept_intro!] and sa_low [concept_intro!] and sv_st [concept_intro!]
  and su_both [concept_intro!]
declare qa_C [concept_intro] and qa_D [concept_intro] and st_sa [concept_intro] and st_la [concept_intro]

text \<open>sw needs eight chains, the i-th of which ends in qa i: so each rests on one disjunction, and
  its theorems serve under every choice of the other branches.\<close>

axiomatization sc :: "nat \<Rightarrow> 'a m \<Rightarrow> 'a m" and sw :: "'a m \<Rightarrow> 'a m \<Rightarrow> 'a m"
  where sc_up: "m (sc i X) \<Longrightarrow> m (sc i (up X))"
    and sc_low: "m (qa i :: 'a m) \<Longrightarrow> m (sc i (low (X :: 'a m)))"
    and sw_sc: "m (sc 1 Y) \<Longrightarrow> m (sc 2 Y) \<Longrightarrow> m (sc 3 Y) \<Longrightarrow> m (sc 4 Y) \<Longrightarrow> m (sc 5 Y) \<Longrightarrow> m (sc 6 Y) \<Longrightarrow>
      m (sc 7 Y) \<Longrightarrow> m (sc 8 Y) \<Longrightarrow> m (sw X Y)"

declare sc_up [concept_intro!] and sc_low [concept_intro!] and sw_sc [concept_intro!]

text \<open>Two goals that need each other: ra needs cA or rb, rb needs cB or ra, and rt needs both.  So
  ra_rb and rb_ra are equivalences, each the converse of the other; unsafe, they would put the
  condition of the other goal farther than the goal's own, and no two solutions would tie.\<close>

axiomatization ra :: "'a m" and rb :: "'a m" and rt :: "'a m" and cA :: bool and cB :: bool
  where ra_A: "cA \<Longrightarrow> m ra"
    and ra_rb: "m (rb :: 'a m) \<Longrightarrow> m (ra :: 'a m)"
    and rb_B: "cB \<Longrightarrow> m rb"
    and rb_ra: "m (ra :: 'a m) \<Longrightarrow> m (rb :: 'a m)"
    and rt_both: "m (ra :: 'a m) \<Longrightarrow> m (rb :: 'a m) \<Longrightarrow> m (rt :: 'a m)"

declare ra_rb [concept_intro!] and rb_ra [concept_intro!] and rt_both [concept_intro!]
declare ra_A [concept_intro] and rb_B [concept_intro]

text \<open>A goal that leaves nothing open, below a disjunction: ua is solved under the hypothesis cH,
  which closes its condition; ub leaves cH or cQ; uc needs ub, and ua under two wrappers.\<close>

axiomatization ua :: "'a m" and ub :: "'a m" and uc :: "'a m"
  where ua_H: "cH \<Longrightarrow> m ua"
    and ub_H: "cH \<Longrightarrow> m ub"
    and ub_Q: "cQ \<Longrightarrow> m ub"
    and uc_all: "m (ub :: 'a m) \<Longrightarrow> (cH \<Longrightarrow> m (ua :: 'a m)) \<Longrightarrow> (cP \<Longrightarrow> cH \<Longrightarrow> m (ua :: 'a m)) \<Longrightarrow>
      m (uc :: 'a m)"

declare ua_H [concept_intro] and ub_H [concept_intro] and ub_Q [concept_intro]
  and uc_all [concept_intro]

text \<open>One proposition as two literals: vb leaves cr x under its own wrapper !!x. x \<in> I ==>, and vc
  has the whole as a condition of its rule, written with ==> where Z is fr and with --> where it
  is cd.  vg and vh each need one of the two, through vd, ve or vf; vt and vu need both, in the
  two orders.\<close>

axiomatization va :: "nat \<Rightarrow> 'a m" and vb :: "nat set \<Rightarrow> 'a m" and vc :: "'a m \<Rightarrow> nat set \<Rightarrow> 'a m"
    and vd :: "'a m \<Rightarrow> nat set \<Rightarrow> 'a m" and ve :: "'a m \<Rightarrow> nat set \<Rightarrow> 'a m" and vf :: "nat set \<Rightarrow> 'a m"
    and vg :: "'a m \<Rightarrow> nat set \<Rightarrow> 'a m" and vh :: "'a m \<Rightarrow> nat set \<Rightarrow> 'a m"
    and vt :: "'a m \<Rightarrow> nat set \<Rightarrow> 'a m" and vu :: "'a m \<Rightarrow> nat set \<Rightarrow> 'a m"
  where va_cr: "cr x \<Longrightarrow> m (va x)"
    and vb_va: "(\<And>x. x \<in> I \<Longrightarrow> m (va x :: 'a m)) \<Longrightarrow> m (vb I :: 'a m)"
    and vc_fr: "(\<And>x. x \<in> I \<Longrightarrow> cr x) \<Longrightarrow> m (vc fr I)"
    and vc_cd: "(\<forall>x. x \<in> I \<longrightarrow> cr x) \<Longrightarrow> m (vc cd I)"
    and vd_vc: "m (vc Z I) \<Longrightarrow> m (vd Z I)"
    and ve_vd: "m (vd Z I) \<Longrightarrow> m (ve Z I)"
    and vf_vb: "m (vb I :: 'a m) \<Longrightarrow> m (vf I :: 'a m)"
    and vg_vb: "m (vb I :: 'a m) \<Longrightarrow> cP \<Longrightarrow> m (vg (Z :: 'a m) I)"
    and vg_ve: "m (ve Z I) \<Longrightarrow> cQ \<Longrightarrow> m (vg Z I)"
    and vh_vd: "m (vd Z I) \<Longrightarrow> cQ \<Longrightarrow> m (vh Z I)"
    and vh_vf: "m (vf I :: 'a m) \<Longrightarrow> cP \<Longrightarrow> m (vh (Z :: 'a m) I)"
    and vt_gh: "m (vg Z I) \<Longrightarrow> m (vh Z I) \<Longrightarrow> m (vt Z I)"
    and vu_hg: "m (vh Z I) \<Longrightarrow> m (vg Z I) \<Longrightarrow> m (vu Z I)"

declare ve_vd [concept_intro!] and vf_vb [concept_intro!]
declare va_cr [concept_intro] and vb_va [concept_intro] and vc_fr [concept_intro]
  and vc_cd [concept_intro] and vd_vc [concept_intro] and vg_vb [concept_intro]
  and vg_ve [concept_intro] and vh_vd [concept_intro] and vh_vf [concept_intro]
  and vt_gh [concept_intro] and vu_hg [concept_intro]

text \<open>A goal that is first needed by a solution that the result leaves out: na by sf and nb leads
  back to na.  nc needs the same goal, with another name for its bound variable.\<close>

axiomatization sf :: "(nat \<Rightarrow> nat) \<Rightarrow> 'a m" and na :: "'a m" and nb :: "'a m" and nc :: "'a m"
    and nt :: "'a m"
  where sf_fr: "m (fr :: 'a m) \<Longrightarrow> m (sf f :: 'a m)"
    and na_P: "cP \<Longrightarrow> m na"
    and na_sf: "m (sf (\<lambda>left. left + left) :: 'a m) \<Longrightarrow> m (nb :: 'a m) \<Longrightarrow> m (na :: 'a m)"
    and nb_na: "m (na :: 'a m) \<Longrightarrow> m (nb :: 'a m)"
    and nc_sf: "m (sf (\<lambda>right. right + right) :: 'a m) \<Longrightarrow> m (nc :: 'a m)"
    and nt_both: "m (na :: 'a m) \<Longrightarrow> m (nc :: 'a m) \<Longrightarrow> m (nt :: 'a m)"

declare sf_fr [concept_intro!] and na_P [concept_intro!] and na_sf [concept_intro!]
  and nb_na [concept_intro!] and nc_sf [concept_intro!] and nt_both [concept_intro!]

text \<open>A structure without a rule: a fact of the proof gives it.\<close>

consts nr :: "'a m"

ML \<open>
structure G =
struct
  (*a structure of n levels, the last of which needs m X*)
  fun levels n X = funpow n (enclose "up (" ")") ("low (" ^ X ^ " :: 'a m)");
  (*a premise P of the structure of each level below the first*)
  fun of_levels P n X = map (fn i => P ^ " (" ^ levels i X ^ ")") (0 upto n - 1);

  (*f in ctxt, with at most number solutions collected, and how many goals the walks in it take
    up*)
  fun counting number f ctxt =
    let
      val walked = Unsynchronized.ref 0;
      val result =
        ctxt |> Config.put Concept_Search.max_solution_number number
        |> Concept_Search.count_walked_for_tests walked |> f;
    in (result, ! walked) end;
  fun show_taken_up (result, walked) = result ^ ", " ^ string_of_int walked ^ " taken up";

  (*a search for s under premises in force, its theorem checked: what show makes of the
    conditions, the number of goals of the derivation, and how many of them the walk takes up*)
  fun searched show closing number ctxt (hyps, s) =
    C.assuming ctxt hyps |> counting number (fn ctxt' =>
      (case Concept_Search.search {max_distance = NONE, closing = closing} ctxt' (S.goal ctxt' s) of
        S.I.Found {value, ...} =>
          show (S.tidied_found' false ctxt' value) ^ " left, " ^
            string_of_int (Inttab.size (#goals (#derivation value))) ^ " goals"
      | S.I.Failed _ => "nothing found"));
  fun search show closing number ctxt goal =
    show_taken_up (searched show closing number ctxt goal);

  (*a tactic on the subgoal of s under these premises: the number of subgoals that it leaves, and
    how many goals the walks in it take up*)
  fun tactic tac number ctxt (hyps, s) =
    ctxt |> counting number (fn ctxt' =>
      let val subgoal = S.goal ctxt' (implode (map (suffix " \<Longrightarrow> ") hyps) ^ s) in
        (case SINGLE (tac ctxt' 1) (Goal.init (Thm.cterm_of ctxt' subgoal)) of
          SOME st => string_of_int (Thm.nprems_of st) ^ " left"
        | NONE => "failed")
      end)
    |> show_taken_up;
  val method =
    Concept_Fact.concept_fact_tac
      {instantiate = false, conditions = true, max_distance = NONE, warn_goal_limit = false};
  val simp = asm_simp_tac o Config.put Concept_Fact.solver_in_simp true;
end;
\<close>

text \<open>Every goal once, at every size: by a search, by the method, and, where nothing stays open, by
  the simplifier; with at most one solution and with at most ten; the last level without a
  condition, with one that a premise closes, and with one that is left.  A goal that leaves a
  condition or has one closed is made anew under other hypotheses in force, so the derivations
  under a parameter in a set have most goals twice there.  The sizes with a condition left are
  small, for reading a condition under many wrappers takes long.\<close>

ML \<open>
  (*a family: its structure without the level, the premises in force at a size, and how many goals
    a derivation of that size has, where the last level has no condition and where it has one*)
  type family =
   {name: string, head: string, in_force: int -> string -> string list, goals: int -> int * int};

  fun once ctxt ({name, head, in_force, goals}: family) =
    let
      fun entries n number (what, X, hyps, count, left, tactics) =
        let
          val goal = (hyps @ in_force n X, "m (" ^ head ^ " (" ^ G.levels n X ^ "))");
          val taken_up = string_of_int count ^ " taken up";
          fun entry how expected actual =
            (commas
              [name, "size " ^ string_of_int n, string_of_int number ^ " solutions", what, how],
              expected, actual);
        in
          entry "search" (left ^ " left, " ^ string_of_int count ^ " goals, " ^ taken_up)
            (G.search (string_of_int o length) C.simp number ctxt goal) ::
          map (fn (how, tac) =>
            entry how (left ^ " left, " ^ taken_up) (G.tactic tac number ctxt goal)) tactics
        end;
      val (method, simp) = (("method", G.method), ("simp", G.simp));
    in
      map_product (fn n => fn number =>
        entries n number ("no condition", "fr", [], #1 (goals n), "0", [method, simp]) @
        entries n number
          ("a condition that closes", "cd", ["cP"], #2 (goals n), "0", [method, simp]))
        [4, 24] [1, 10] @
      map_product (fn n => fn number =>
        entries n number ("a condition", "cd", [], #2 (goals n), "1", [method])) [2, 4] [1, 10]
      |> flat
    end;
\<close>

lemma
  fixes I :: "nat set" and y :: nat
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun none _ _ = [];
    fun twice n = (2 * n + 1, 2 * n + 2);
    fun anew n = (2 * n + 1, 4 * n + 2);
    val _ = S.expect (maps (once ctxt)
     [{name = "two premises", head = "da", in_force = none, goals = twice},
      {name = "the next two levels", head = "fb", in_force = none, goals = fn n => (n + 1, n + 2)},
      {name = "under a parameter", head = "xa", in_force = none, goals = twice},
      {name = "under a hypothesis", head = "ya", in_force = none, goals = twice},
      {name = "under a hypothesis in force", head = "ya", in_force = K (K ["cH"]), goals = twice},
      {name = "under a parameter in a set", head = "ia I", in_force = none, goals = anew},
      {name = "under two parameters with two hypotheses", head = "wa I", in_force = none,
        goals = anew},
      {name = "under copies of premises in force", head = "ja",
        in_force = G.of_levels "y \<in> js", goals = twice},
      {name = "a premise in force repeated at each level", head = "ha",
        in_force = G.of_levels "hc", goals = twice}]);
  \<close>
  show ?thesis ..
qed

text \<open>Where conditions tie, the walk is done under each branch of their disjunction.  A goal is taken
  up again under another branch where its theorem rests on the one before, or where it was not
  proved there.  So two branches give up to twice as many goals, at every size, and each level of
  a chain adds the same number, also beside a condition on the parameter of each opening.  With
  ten solutions the sizes are small, for the search itself takes twice as long with each level
  more where conditions tie.\<close>

lemma
  fixes I :: "nat set"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun all conditions = "[" ^ commas conditions ^ "]";
    fun found closing number s = G.search all closing number ctxt ([], "m (" ^ s ^ " :: 'a m)");
    (*size 24 has the distance 300*)
    fun either number n =
      G.search all C.none number (Config.put Concept_Search.max_leaps 400 ctxt)
        ([], "m (ka (" ^ G.levels n "fr" ^ ") :: 'a m)");

    (*the walk of a chain at three sizes, each two levels above the one before: how many goals
      it takes up more each time*)
    fun growth (head, low) =
      let
        fun walked n =
          #2 (G.searched all C.none 10 ctxt
            ([], "m (" ^ head ^ " (" ^ G.levels n "cd" ^ ") (" ^ G.levels n low ^ "))"));
      in commas (map string_of_int [walked 4 - walked 2, walked 6 - walked 4]) end;

    (*ctxt with the fact m nr, which rests on hc of every level: assumptions of the proof, which
      are not in force*)
    fun resting n =
      let
        val cts = map (Thm.cterm_of ctxt o S.goal ctxt) (G.of_levels "hc" n "nr");
        val (assumed, ctxt') = Assumption.add_assumes cts ctxt;
        val rule =
          Skip_Proof.make_thm (Proof_Context.theory_of ctxt)
            (Logic.list_implies (map Thm.term_of cts, S.goal ctxt "m (nr :: 'a m)"));
      in
        ctxt' |> Proof_Context.note_thms ""
          ((Binding.name "nr_m", map (Attrib.attribute ctxt') @{attributes [concept_intro]}),
            [([Drule.implies_elim_list rule assumed], [])]) |> #2
      end;
    fun rests n = G.search all C.none 10 (resting n) ([], "m (ha (" ^ G.levels n "nr" ^ "))");

    (*the lines of the trace that say which rule was applied to which goal*)
    fun applied number s =
      S.traced (fn () =>
        ignore (Concept_Search.search {max_distance = NONE, closing = C.none}
          (ctxt |> Config.put Concept_Type.trace true
            |> Config.put Concept_Search.max_solution_number number)
          (S.goal ctxt ("m (" ^ s ^ " :: 'a m)"))))
      |> filter (String.isSubstring "applied the rule");
    val once = applied 1 ("da (" ^ G.levels 2 "fr" ^ ")");
    fun lines_with s = string_of_int o length o filter (String.isSubstring s);

    val _ = S.expect
     [("one condition or another, size 4, one solution", "[cP] left, 5 goals, 5 taken up",
        either 1 4),
      ("one condition or another, size 24, one solution", "[cP] left, 25 goals, 25 taken up",
        either 1 24),
      ("one condition or another, size 4", "[cP \<or> cQ] left, 5 goals, 9 taken up",
        either 10 4),
      ("one condition or another, size 12", "[cP \<or> cQ] left, 13 goals, 25 taken up",
        either 10 12),
      ("a chain under a parameter", "16, 16", growth ("gt fr", "ce")),
      ("a chain under a parameter, beside a condition on it", "18, 18", growth ("gt cd", "ce")),
      ("a chain under a parameter in a set", "22, 22", growth ("ot I", "ce")),
      ("a chain under a parameter in a set, beside a condition on it", "22, 22",
        growth ("et I", "ce")),
      ("a chain under each choice of eight branches", "2050, 2050", growth ("st", "qc")),
      ("eight chains, each above a disjunction", "32, 32", growth ("sw", "cd")),
      ("a chain under each choice of eight branches, twice", "9 left, 24 goals, 4899 taken up",
        G.search (string_of_int o length) C.none 10
          (Config.put Concept_Search.max_leaps 40 ctxt)
          ([], "m (su (" ^ G.levels 2 "cd" ^ ") (" ^ G.levels 2 "qc" ^ "))")),
      ("a fact that rests on an assumption of each level, size 4", "[] left, 9 goals, 9 taken up",
        rests 4),
      ("a fact that rests on an assumption of each level, size 24",
        "[] left, 49 goals, 49 taken up", rests 24),
      (*rt has two solutions of ra and of rb each; below the other, each of them has one*)
      ("two goals that need each other", "[cA \<or> cB] left, 5 goals, 8 taken up",
        found C.none 10 "rt"),
      (*under cH and under cQ, uc and ub are taken up; ua, which leaves nothing, once*)
      ("a goal that leaves nothing, below a disjunction", "[cH \<or> cQ] left, 3 goals, 5 taken up",
        found C.simp 10 "uc"),
      ("one proposition as two literals, with ==>",
        "[(\<forall>x. x \<in> I \<longrightarrow> cr x) \<and> cP \<or> (\<forall>x. x \<in> I \<longrightarrow> cr x) \<and> cQ] left, 9 goals, 14 taken up",
        found C.none 10 "vt fr I"),
      ("one proposition as two literals, with ==>, in the other order",
        "[(\<forall>x. x \<in> I \<longrightarrow> cr x) \<and> cQ \<or> (\<forall>x. x \<in> I \<longrightarrow> cr x) \<and> cP] left, 9 goals, 14 taken up",
        found C.none 10 "vu fr I"),
      ("one proposition as two literals, with -->",
        "[(\<forall>x. x \<in> I \<longrightarrow> cr x) \<and> cP \<or> (\<forall>x. x \<in> I \<longrightarrow> cr x) \<and> cQ] left, 9 goals, 14 taken up",
        found C.none 10 "vt cd I"),
      ("one proposition as two literals, with -->, in the other order",
        "[(\<forall>x. x \<in> I \<longrightarrow> cr x) \<and> cQ \<or> (\<forall>x. x \<in> I \<longrightarrow> cr x) \<and> cP] left, 9 goals, 14 taken up",
        found C.none 10 "vu cd I"),
      ("the trace tells the rule of each of 5 goals once", "5, 5",
        commas (map (string_of_int o length) [once, distinct (op =) once])),
      ("the trace writes a goal as the result does", "4 lines, 2 with right, 0 with left",
        let val lines = applied 10 "nt" in
          lines_with "" lines ^ " lines, " ^ lines_with "right." lines ^ " with right, " ^
            lines_with "left." lines ^ " with left"
        end)];
  \<close>
  show ?thesis ..
qed

end
