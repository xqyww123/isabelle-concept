(*A premise that the form needs: the held form is stored*)
theory G1_Held
  imports G_World
begin

ML \<open>G.start \<^theory>\<close>

axiomatization hh cc dd ee :: "nat \<Rightarrow> 'a monoid" and gg :: "'a monoid \<Rightarrow> 'a monoid"
  and Pp :: "nat \<Rightarrow> bool"
  where h_c: "hh x = cc x" and c_d: "Pp x \<Longrightarrow> cc x = dd x" and g_e: "gg (cc x) = ee x"
setup \<open>Context.theory_map (Concept_Type.map_selector_simpset
  (Simplifier.add_simps @{thms h_c c_d g_e}))\<close>

ML \<open>
  val ctxt0 = G.fixed [("a", "nat")] \<^context>;
  val ctxt = G.handed ctxt0 ["Pp a \<Longrightarrow> monoid (gg (hh a) :: int monoid)"];
  val seen = G.entries ctxt ["monoid (gg (dd a) :: int monoid)", "monoid (ee a :: int monoid)"];
  val _ = G.note \<^theory> ("entries: " ^ seen);
  val ok = String.isSubstring "gg (dd a)" seen andalso not (String.isSubstring "ee a" seen);
  val _ = G.note \<^theory> ((if ok then "PASS" else "FAIL") ^ " | the held form is stored");
  val _ = if ok then () else error "FAIL";
\<close>

end
