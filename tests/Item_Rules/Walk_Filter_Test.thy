(*The walk along parent edges that enters only concepts that give the target
  (CONCEPT_ITEM_RULES_PLAN.md 6, the cost of a read): for every two concepts of Items_Base, what
  the walk to a concept gives is what the whole walk gives on that concept, in the same order and
  with the same steps; whether a fact gives a concept fact is answered as by the whole walk; the
  concepts that a concept gives, as stored where it is declared, are those of the whole walk.
  Mutation: a walk that enters too little (only the target itself, say) loses the facts on other
  structures and fails here, and so does a stored set with a concept too many or too few; a walk
  that prunes nothing is seen only by its time.  What each check checks goes to
  walk_filter_test.out next to this theory*)
theory Walk_Filter_Test
  imports Items_Base
begin

ML \<open>
local
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val {check, note, finish} = IT.checker thy "walk_filter_test.out";
  val names =
    ["monoid", "comm_monoid", "group", "comm_group", "ring", "cring", "field", "twin", "dec",
     "graded", "tf", "twinr", "quad", "zfn"];
  val concepts = map (IT.full thy) names;
  fun start C = (C, Syntax.read_term ctxt ("S :: 'a " ^ Long_Name.base_name C));
  fun same_facts (l, l') =
    eq_list (fn ((E, w, s), (E', w', s')) => E = E' andalso w aconv w' andalso s = s') (l, l');
  val pairs = maps (fn C => map (pair C) concepts) concepts;
  val _ =
    pairs |> List.app (fn (C, D) =>
      let
        val whole = Concept_Package.along_parent_edges (K true) thy (start C);
        val to_D = Concept_Package.along_parent_edges_to thy D (start C);
      in
        check ("to " ^ Long_Name.base_name D ^ " from " ^ Long_Name.base_name C)
          (same_facts (to_D, filter (fn (E, _, _) => E = D) whole))
      end);
  val reached = pairs |> filter (fn (C, D) =>
    not (null (Concept_Package.along_parent_edges_to thy D (start C))));
  val _ = note ("pairs " ^ string_of_int (length pairs) ^ ", with a fact on the target " ^
    string_of_int (length reached));
  val _ = check "some pairs reach a concept on another structure"
    (exists (fn (C, D) =>
      exists (fn (_, w, _) => not (w aconv #2 (start C)))
        (Concept_Package.along_parent_edges_to thy D (start C))) reached);
  (*the concepts of the whole walk; every structure that it reaches, and every concept on it*)
  val _ =
    concepts |> List.app (fn C =>
      let val whole = Concept_Package.along_parent_edges (K true) thy (start C) in
        check ("concepts given by " ^ Long_Name.base_name C)
          (eq_set (op =) (Concept_Package.concepts_given thy C, distinct (op =) (map #1 whole)));
        whole |> List.app (fn (_, u, _) =>
          concepts |> List.app (fn D =>
            check ("gives " ^ Long_Name.base_name D ^ " at " ^ IT.show ctxt u ^ " from " ^
                Long_Name.base_name C)
              (Concept_Package.gives_along_parent_edges thy (start C) (D, u) =
                member (op =) (Concept_Package.given_in_search thy (start C) u) D)))
      end);
in
  val _ = finish ()
end
\<close>

end
