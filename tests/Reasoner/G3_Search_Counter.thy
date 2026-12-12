(*Under a Search_Counter the searches are counted as without the guard*)
theory G3_Search_Counter
  imports G_World
begin

ML \<open>G.start \<^theory>\<close>

axiomatization vv ww ow :: "nat \<Rightarrow> int monoid" and Pq :: "int monoid \<Rightarrow> bool"
  where v_w: "vv x = ww x" and pq: "monoid (ow x) \<Longrightarrow> Pq (ow x) = True"
declare pq [simp]
setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms v_w}))\<close>

ML \<open>
  val ctxt0 = G.fixed [("x", "nat")] \<^context>;
  val counter = Unsynchronized.ref 0;
  val ctxt = ctxt0 |> Concept_Search.with_search_counter counter;
  val r =
    (case Exn.result (G.handed ctxt) ["Pq (ow x) \<Longrightarrow> monoid (vv x)"] of
      Exn.Res _ => "done"
    | Exn.Exn exn => "raised " ^ G.clean (Runtime.exn_message exn));
  val _ =
    G.expect \<^theory> (r ^ ", searches counted " ^ string_of_int (! counter))
      "done, searches counted 2";
\<close>

end
