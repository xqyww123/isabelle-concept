(*first test of the search for concept facts on the type layer without record extension: goals
  proved by the method and by the solver in simp, and the condition of a rule closed*)
theory Search_Smoke
  imports Concept.Concept
begin

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
    and unit [simp]: "one \<in> carrier" "x \<in> carrier \<Longrightarrow> mult one x = x"
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
  + assumes inv_closed: "x \<in> carrier \<Longrightarrow> inv x \<in> carrier"
concept 'a order = carrier :: "'a set" + le :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes refl: "x \<in> carrier \<Longrightarrow> le x x"
concept 'a ordered_group = "'a group" + ord: "'a order" where carrier = carrier + bound :: 'a
concept 'a comm_group = "'a group"
  + assumes comm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"
concept 'a cog = "'a ordered_group" + assumes cg: "comm_group (ordered_group.group \<S>)"

text \<open>by the method: up the views of major parents, a view with a qualifier, a step on the
  structure itself, an assumption under a view, the predicate of all concepts\<close>
lemma "group G \<Longrightarrow> monoid (group.monoid G)" by concept_fact
lemma "ordered_group G \<Longrightarrow> monoid (group.monoid (ordered_group.group G))" by concept_fact
lemma "ordered_group G \<Longrightarrow> order (ordered_group.ord G)" by concept_fact
lemma "comm_group G \<Longrightarrow> group G" by concept_fact
lemma "cog G \<Longrightarrow> comm_group (ordered_group.group G)" by concept_fact
lemma "cog G \<Longrightarrow> concept G" by concept_fact

text \<open>by the solver concept_fact, in simp\<close>
lemma "group G \<Longrightarrow> monoid (group.monoid G)" by simp
lemma "cog G \<Longrightarrow> monoid (group.monoid (ordered_group.group G))" by simp

text \<open>the condition monoid ?S of the rule unit is closed by a search\<close>
lemma "group G \<Longrightarrow> monoid.one (group.monoid G) \<in> monoid.carrier (group.monoid G)" by simp
lemma
  "cog G \<Longrightarrow> x \<in> monoid.carrier (group.monoid (ordered_group.group G)) \<Longrightarrow>
    monoid.mult (group.monoid (ordered_group.group G))
      (monoid.one (group.monoid (ordered_group.group G))) x = x"
  by simp

text \<open>A goal is matched as it is written, before its form: the predicate of all concepts on a
  view of a major parent has the form concept G, under whose key no rule is; as it is written
  it stands under the key of the view, where the rule of the user gives comm_monoid of that
  view, and comm_monoid gives the predicate\<close>
concept 'a comm_monoid = "'a monoid"
  + assumes mcomm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"
consts abelian :: "'a group \<Rightarrow> bool"
lemma abelian_monoid [concept_intro]: "abelian G \<Longrightarrow> comm_monoid (group.monoid G)"
  sorry
lemma as_written: "abelian G \<Longrightarrow> concept (group.monoid G)" by concept_fact
lemma "abelian G \<Longrightarrow> comm_monoid (group.monoid G)" by concept_fact

text \<open>what does not follow is not proved\<close>
ML \<open>
  val ctxt = \<^context>;
  fun proved s =
    let val goal = Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt s)) in
      exists Thm.no_prems
        (Seq.list_of
          (Concept_Fact.concept_fact_tac
          {instantiate = false, conditions = true, max_distance = NONE, warn_goal_limit = false}
          ctxt 1
            goal))
    end;
  val _ = \<^assert> (proved "group G \<Longrightarrow> monoid (group.monoid G)");
  val _ = \<^assert> (not (proved "monoid M \<Longrightarrow> group G"));
  val _ = \<^assert> (not (proved "group G \<Longrightarrow> comm_group G"));
\<close>

text \<open>a counter of searches (for zone E): with one put, a search on a concept goal is not made,
  the counter goes up and Search_Needed is raised; a goal that is no concept fact leaves it\<close>
ML \<open>
  local
    val counter = Unsynchronized.ref 0;
    val ctxt = Concept_Search.with_search_counter counter \<^context>;
    val args = {max_distance = NONE, closing = Concept_Search.lookup_only};
    val concept_goal = \<^prop>\<open>monoid (group.monoid G)\<close>;
    val needed =
      (Concept_Search.search args ctxt concept_goal; false)
        handle Concept_Search.Search_Needed => true;
    val other =
      (case Concept_Search.search args ctxt \<^prop>\<open>finite (A :: nat set)\<close> of
        Concept_Reasoner.Failed Concept_Reasoner.Not_Concept_Goal => true
      | _ => false);
    (*without the counter the search is made as before*)
    val made =
      (case Concept_Search.search args \<^context> concept_goal of
        Concept_Reasoner.Failed _ => true
      | Concept_Reasoner.Found _ => true);
  in
    val _ = \<^assert> (needed andalso other andalso made andalso ! counter = 1);
  end;
\<close>

end
