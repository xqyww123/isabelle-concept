(*The count of a traversal reads whether an entry of a fact is new from the table (in_table),
  without putting it: so the simplifier that a put runs on a value argument starts no search
  there.  relv G gives the part comm_group (zv G (hv G)), whose value argument hv G the
  conditional simp rule hv_eq rewrites under the concept fact group G: the solver concept_fact
  is asked once, by the put, and the entries are those of the put.  Read by the counters of the
  search around extract_concepts; what is checked goes to count_searches.out*)
theory Count_Searches
  imports Items_Base
begin

axiomatization zv :: "'a group \<Rightarrow> nat \<Rightarrow> 'a group" and hv :: "'a group \<Rightarrow> nat"
  and relv :: "'a group \<Rightarrow> bool"
  where ev: "relv G \<Longrightarrow> comm_group (zv G (hv G))"
    and hv_eq: "Items_Base.group G \<Longrightarrow> hv G = 0"

declare ev [concept_extraction] and hv_eq [simp]

lemma
  fixes G0 :: "int group" and G1 :: "int group"
  assumes g1: "Items_Base.group G1"
  shows True
proof -
  ML_val \<open>
    structure R = Concept_Reasoner;
    val {check, finish, ...} = IT.checker \<^theory> "count_searches.out";
    (*s handed over: the searches made and the goals told, and the entries it puts*)
    fun handed s ctxt0 =
      let
        val made = Unsynchronized.ref 0 and goals = Unsynchronized.ref 0;
        val ctxt =
          ctxt0 |> Concept_Search.count_made_for_tests made
          |> Concept_Search.count_goals_for_tests goals;
        val (ths, ctxt1) = Assumption.add_assumes [Thm.cterm_of ctxt (IT.prop ctxt s)] ctxt;
        val ctxt2 = R.extract_concepts ths ctxt1;
        val new =
          subtract (op aconv) (#entries (R.contextual_contents ctxt1))
            (#entries (R.contextual_contents ctxt2));
      in ((! made, ! goals), map (IT.show ctxt2) new) end;
    val ctxt = \<^context>;
    val _ =
      [("relv G0, group G0 unknown", "relv G0", ctxt, ["comm_group (zv G0 (hv G0))"]),
       ("relv G1, group G1 in hand", "relv G1", R.extract_concepts @{thms g1} ctxt,
        ["comm_group (zv G1 (hv G1))", "comm_group (zv G1 0)"])]
      |> List.app (fn (what, s, ctxt0, entries) =>
        let val (counts, new) = handed s ctxt0 in
          check (what ^ ": one search made, one goal told") (counts = (1, 1));
          check (what ^ ": the entries put are " ^ commas entries) (new = entries)
        end);
    val _ = finish ();
  \<close>
  show True ..
qed

end
