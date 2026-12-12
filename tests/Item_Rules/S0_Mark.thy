(*through_body (33.4 of CONCEPT_DESIGN_B_REASONING.md): the copy of an import at an instance in a
  concept, joined with the completion through sub, takes no step of another instance in a concept
  (nrm)*)
theory S0_Mark
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

lemma se: "w (c a) = v a" sorry
lemma ne: "v (m b) = u b" sorry
lemma cp: "Pk (c a :: 'a semigroup) \<Longrightarrow> csg (w (c a :: 'a semigroup))" sorry

lemma r [concept_intro]: "Pk S \<Longrightarrow> csg (w S)" sorry
setup \<open>S0.feed (Concept_Reasoner.Instance \<^const_name>\<open>group.sub\<close>) @{thms se}\<close>
text \<open>the copy of the import at an instance in a concept: it has passed through the instance,
  and is in the table in its own right\<close>
setup \<open>Concept_Reasoner.add_system_entries Position.none
  [{rule = @{thm cp}, safety = Concept_Reasoner.Unsafe, through_body = true}]\<close>
setup \<open>S0.feed (Concept_Reasoner.Instance \<^const_name>\<open>group.nrm\<close>) @{thms ne}\<close>

ML \<open>
  S0.expect \<^context> "the copy joined with the completion through sub" "Pk (c ?a) \<Longrightarrow> csg (v ?a)" true;
  S0.note \<^theory>
    ((case S0.note_of \<^context> "Pk (c ?a) \<Longrightarrow> csg (v ?a)" of
        SOME (_, true) => "PASS"
      | _ => "FAIL") ^ " | the joined entry has passed through an instance in a concept");
  S0.expect \<^context> "no step of another instance in a concept" "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" false
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
