(*A procedure other than a selector simproc closes a step from a held premise without the
  prover: a passive simproc on fm x, in the selector Simpset, that rewrites fm at5 to fm at1
  only where okc at5 is among the premises of the simplifier.  The held form must be stored:
  sq (fm at1); with nothing held it stays sq (fm at5)*)
theory G7_Procedure_Held
  imports G_World
begin

ML \<open>G.start \<^theory>\<close>

definition fm :: "int \<Rightarrow> int" where "fm x = x mod 4"
definition okc :: "int \<Rightarrow> bool" where "okc x \<longleftrightarrow> True"
definition at1 :: int where "at1 = 1"
definition at5 :: int where "at5 = 5"

lemma fm_at5_at1: "fm at5 = fm at1" by (simp add: fm_def at5_def at1_def)

axiomatization sq :: "int \<Rightarrow> int monoid"

simproc_setup passive fm_from_prems ("fm x") = \<open>
  K (fn ctxt => fn ct =>
    if Thm.term_of ct aconv \<^term>\<open>fm at5\<close> andalso
      exists (fn th => Thm.prop_of th aconv \<^prop>\<open>okc at5\<close>) (Simplifier.prems_of ctxt)
    then SOME @{thm fm_at5_at1 [THEN eq_reflection]}
    else NONE)\<close>

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_proc \<^simproc>\<open>fm_from_prems\<close>))\<close>

ML \<open>
  val ctxt = G.handed \<^context> ["okc at5 \<Longrightarrow> monoid (sq (fm at5))"];
  val seen = G.entries ctxt ["monoid (sq (fm at1))"];
  val _ =
    G.expect \<^theory> ("entries: " ^ seen)
      "entries: okc at5 \<Longrightarrow> G_World.monoid (sq (fm at1))";
\<close>

end
