(*A run with nothing held that calls the prover is thrown away: it makes no search and tells
  no goal, so the counts are those without the guard*)
theory G5_Wasted
  imports G_World
begin

ML \<open>G.start \<^theory>\<close>

axiomatization hh2 dd2 :: "int monoid \<Rightarrow> int monoid" and kk :: "nat \<Rightarrow> int monoid"
  and Pr :: "nat \<Rightarrow> bool"
  where c2: "concept M \<Longrightarrow> hh2 M = dd2 M"
setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms c2}))\<close>

ML \<open>
  val ctxt0 = G.fixed [("a", "nat")] \<^context>;
  val made = Unsynchronized.ref 0;
  val goals = Unsynchronized.ref 0;
  val ctxt =
    ctxt0 |> Concept_Search.count_made_for_tests made |> Concept_Search.count_goals_for_tests goals;
  val ctxt' = G.handed ctxt ["Pr a \<Longrightarrow> monoid (hh2 (kk a))"];
  val _ =
    G.expect \<^theory>
      ("made=" ^ string_of_int (! made) ^ " goals=" ^ string_of_int (! goals) ^
        " | entries: " ^ G.entries ctxt' ["monoid (hh2 (kk a))", "monoid (dd2 (kk a))"])
      "made=8 goals=8 | entries: Pr a \<Longrightarrow> G_World.monoid (hh2 (kk a))";
\<close>

end
