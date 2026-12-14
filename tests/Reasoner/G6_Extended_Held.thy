(*An extended rule closes a condition from a held premise without the prover: a condition
  solver whose solve reads the premises of the simplifier, and an extended congruence rule
  whose condition it accepts.  The held form must be stored: sq (fm at1); with nothing held it
  stays sq (fm at5)*)
theory G6_Extended_Held
  imports G_World
begin

ML \<open>G.start \<^theory>\<close>

definition eqm :: "int \<Rightarrow> int \<Rightarrow> bool" where "eqm x y \<longleftrightarrow> x mod 4 = y mod 4"
definition fm :: "int \<Rightarrow> int" where "fm x = x mod 4"
definition okc :: "int \<Rightarrow> bool" where "okc x \<longleftrightarrow> True"
definition at1 :: int where "at1 = 1"
definition at5 :: int where "at5 = 5"

lemma eqm_refl: "eqm x x" by (simp add: eqm_def)
lemma eqm_trans [trans]: "eqm x y \<Longrightarrow> eqm y z \<Longrightarrow> eqm x z" by (simp add: eqm_def)
declare eqm_refl [cong "eqm"]
lemma fm_cong: "okc x \<Longrightarrow> eqm x x' \<Longrightarrow> fm x = fm x'" by (simp add: eqm_def fm_def)
lemma at5_at1: "eqm at5 at1" by (simp add: eqm_def at5_def at1_def)
text \<open>an ordinary rule with fm at its head, so that the package's check before the selector
  Simpset (which reads the left sides of ordinary rules only) lets it run on fm\<close>
lemma fm_fm: "fm (fm x) = fm x" by (simp add: fm_def)

axiomatization sq :: "int \<Rightarrow> int monoid"

ML \<open>
(*accepts okc _ and closes it from a premise of the simplifier only, without the prover*)
val from_prems : Raw_Simplifier.condition_solver =
  {priority = 0,
   accepts = fn _ => fn t =>
     (case t of
       \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>okc for _\<close>\<close>\<close> => true
     | _ => false),
   solve = SOME (fn ctxt => fn ct =>
     find_first (fn th => Thm.prop_of th aconv Thm.term_of ct) (Simplifier.prems_of ctxt))};
\<close>

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (fn ctxt =>
  ctxt
  |> Simplifier.add_simp @{thm eqm_refl}
  |> (fn c => Context.proof_of (the (Simplifier.add_extended_cong NONE @{thm fm_cong} (Context.Proof c))))
  |> Simplifier.add_simp @{thm at5_at1}
  |> Simplifier.add_simp @{thm fm_fm}
  |> Raw_Simplifier.add_condition_solver ("G6_Extended_Held.from_prems", from_prems)))\<close>

ML \<open>
  val ctxt = G.handed \<^context> ["okc at5 \<Longrightarrow> monoid (sq (fm at5))"];
  val seen = G.entries ctxt ["monoid (sq (fm at1))"];
  val _ =
    G.expect \<^theory> ("entries: " ^ seen)
      "entries: okc at5 \<Longrightarrow> G_World.monoid (sq (fm at1))";
\<close>

end
