(*A counter of the package open around of_thm, at every bound from 0 to 40: the premises are
  held, so the counts are those without the guard*)
theory G2_Counter
  imports G_World
begin

ML \<open>G.start \<^theory>\<close>

axiomatization aa bb :: "int monoid" and Qq :: "int monoid \<Rightarrow> bool"
  and vv ww :: "nat \<Rightarrow> int monoid"
  where a_b: "aa = bb" and v_w: "vv x = ww x"
setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms a_b v_w}))\<close>

ML \<open>
  val ctxt0 = G.fixed [("x", "nat")] \<^context>;
  val fact = "Qq aa \<Longrightarrow> monoid (vv x)";
  val H = Thm.assume (Thm.cterm_of ctxt0 (G.prop ctxt0 fact));
  val c = G.prop ctxt0 "x + 0 = x";
  fun msg exn = "error " ^ G.clean (Runtime.exn_message exn);
  fun closing n =
    (case
      Exn.result (Concept_Search.closing_run_for_tests (Concept_Search.simplifier (SOME n))
        (ctxt0 |> Concept_Search.with_premises [H])) c
     of
      Exn.Res (_, NONE) => "reached"
    | Exn.Res (_, SOME NONE) => "open"
    | Exn.Res (_, SOME (SOME _)) => "closed"
    | Exn.Exn exn => msg exn);
  fun bounded n =
    (case Exn.result (Simp_Steps.limited n (fn ctxt => G.handed ctxt [fact])) ctxt0 of
      Exn.Res NONE => "stopped"
    | Exn.Res (SOME ctxt) => "done " ^ G.entries ctxt ["monoid (ww x)"]
    | Exn.Exn exn => msg exn);
  fun line n c b = "n = " ^ string_of_int n ^ " | closing " ^ c ^ " | bounded " ^ b;
  (*the closing run reaches the bound below 7 steps; making the form stops below 4*)
  fun expected n =
    line n (if n < 7 then "reached" else "closed")
      (if n < 4 then "stopped" else "done Qq aa \<Longrightarrow> G_World.monoid (ww x)");
  val _ = List.app (fn n => G.expect \<^theory> (line n (closing n) (bounded n)) (expected n))
    (0 upto 40);
\<close>

end
