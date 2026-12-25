(*the cache of the searches (WITH_CONCEPT_CACHE_PLAN.md, section 8.1): a first set of cases*)
theory Search_Cache_Test
  imports Search_Test
begin

ML \<open>
  val ctxt = \<^context>;
  val closing = Concept_Search.lookup_only;
  fun searched ctxt' s =
    Concept_Search.search_with_counts {max_distance = NONE, closing = closing} ctxt'
      (S.goal ctxt' s);
  fun shown ctxt' (result, {keys, goals, way}) =
    S.result ctxt' result ^ "; keys " ^ string_of_int keys ^ "; goals " ^ string_of_int goals ^
    "; way " ^ string_of_int (length way);
  (*f in a table of its own, with the searches that the cache did not give counted*)
  fun in_table f ctxt' =
    let
      val made = Unsynchronized.ref 0;
      val ctxt'' = Concept_Search.count_made_for_tests made ctxt';
    in (#1 (Concept.with_concept_cache (fn c => fn () => (f c, c)) ctxt'' ()), ! made) end;
  val without_cache = Config.put Concept_Search.cache_for_tests false;

  (*1. With the cache and without, the same results and counts, on cases of Search_Test*)
  val goals =
    ["cgrp (center G)", "grp (sub G H)", "cgrp (sub G H)", "grp (prod F)", "cgrp (prod F)",
     "grp (gprod I F)", "cgrp (quo G H)", "cgrp (dip G H)", "grp (twin G H)",
     "grp (gprod2 I J E)"];
  val _ = goals |> List.app (fn s =>
    let
      val with_it = #1 (in_table (fn c => (shown c (searched c s), shown c (searched c s))) ctxt);
      val without = shown ctxt (searched (without_cache ctxt) s);
    in
      if #1 with_it = without andalso #2 with_it = without then ()
      else error ("With the cache and without differ on " ^ s ^ ":\n" ^ #1 with_it ^ "\n" ^
        #2 with_it ^ "\n" ^ without)
    end);

  (*2. The same goal under the same premises twice in one table: the second is given*)
  val (_, made) =
    in_table (fn c => (searched c "cgrp (center G)", searched c "cgrp (center G)")) ctxt;
  val _ = \<^assert> (made = 1);
  (*without the cache, the cache is not asked, and the counter counts nothing*)
  val (_, made') =
    in_table (fn c => (searched c "cgrp (center G)", searched c "cgrp (center G)"))
      (without_cache ctxt);
  val _ = \<^assert> (made' = 0);

  (*3. Another premise in the slot Premises: not given*)
  val grp_G = Thm.assume (Thm.cterm_of ctxt (S.goal ctxt "grp G"));
  val (_, made'') =
    in_table (fn c =>
      (searched c "cgrp (center G)",
       searched (Concept_Search.with_premises [grp_G] c) "cgrp (center G)")) ctxt;
  val _ = \<^assert> (made'' = 2);

  (*3. The premises of the slot Premises, those of the simplifier, and those it has assumed, each
    as a list: the same goal under each pair below is searched twice; under the same premises
    of the same kind, once*)
  val goal_of = Thm.cterm_of ctxt o S.goal ctxt;
  val cgrp_G = Thm.assume (goal_of "cgrp G");
  (*grp G as a proved fact: its hypotheses do not have its proposition*)
  val grp_G_proved =
    Thm.implies_elim
      (Thm.assume (Thm.cterm_of ctxt (Logic.mk_implies (S.goal ctxt "cgrp G", S.goal ctxt "grp G"))))
      cgrp_G;
  (*the simpset of the call is noted first, as at the entry of simp: add_prems makes another
    simpset, and the key compares the one of the call by identity*)
  fun noted c = Concept_Type.note_call_simpset (Simplifier.simpset_of c) c;
  fun made_for preps =
    #2 (in_table (fn c => map (fn prep => searched (prep (noted c)) "cgrp (center G)") preps)
      ctxt);
  val premises = Concept_Search.with_premises;
  val cases3 =
    [("one premise more", [premises [grp_G], premises [grp_G, cgrp_G]], 2),
     ("the same premises in another order", [premises [grp_G, cgrp_G], premises [cgrp_G, grp_G]], 2),
     ("in the slot Premises and assumed by the simplifier",
       [premises [grp_G], Simplifier.add_prems [grp_G]], 2),
     ("assumed by the simplifier and a proved fact put by add_prems",
       [Simplifier.add_prems [grp_G], Simplifier.add_prems [grp_G_proved]], 2),
     ("a proved fact more among the premises of the simplifier, none assumed",
       [I, Simplifier.add_prems [grp_G_proved]], 2),
     ("the same premises of the same kind", [premises [grp_G, cgrp_G], premises [grp_G, cgrp_G]], 1),
     ("the same premises assumed by the simplifier",
       [Simplifier.add_prems [grp_G], Simplifier.add_prems [grp_G]], 1)];
  val _ = cases3 |> List.app (fn (name, preps, expected) =>
    let val n = made_for preps in
      if n = expected then ()
      else error ("Case 3, " ^ name ^ ": " ^ string_of_int n ^ " searches made, not " ^
        string_of_int expected)
    end);

  (*12. with_concept_cache: the context it gives back has the table that was there before, or
    none; a table inside it is new.  without_concept_cache: every outermost search in it has a
    table of its own; outside it the table is there again*)
  val cgrp_center = "cgrp (center G)";
  val made12 = Unsynchronized.ref 0;
  val ctxt12 = Concept_Search.count_made_for_tests made12 ctxt;
  fun search12 c = ignore (searched c cgrp_center);
  val back = #2 (Concept.with_concept_cache (fn c => fn () => (search12 c, c)) ctxt12 ());
  val _ = \<^assert> (! made12 = 1);
  val _ = (search12 back; search12 back);
  val _ = \<^assert> (! made12 = 3);
  val _ = made12 := 0;
  val _ =
    Concept.with_concept_cache (fn outer => fn () =>
      let
        val _ = search12 outer;
        val outer' = #2 (Concept.with_concept_cache (fn inner => fn () =>
          (search12 inner; search12 inner; ((), inner))) outer ());
        val _ = \<^assert> (! made12 = 2);
        val _ = search12 outer';
        val _ = \<^assert> (! made12 = 2);
        val outer'' = #2 (Concept.without_concept_cache (fn none => fn () =>
          (search12 none; search12 none; ((), none))) outer' ());
        val _ = \<^assert> (! made12 = 4);
        val _ = search12 outer'';
        val _ = \<^assert> (! made12 = 4);
      in ((), outer'') end) ctxt12 ();


  (*18. A record with a variable that a rule leaves (mid_at leaves ?x in its condition), given
    twice in one table: the variable has an index of its own in each of the three results, as
    in three searches without the cache; the results are the same otherwise, and each is
    proved*)
  fun thrice c =
    let
      fun proved () =
        (case #1 (searched c "cgrp (mid (G0 :: 'a grp))") of
          S.I.Found {value, ...} => Concept_Search.prove c value
        | _ => error "Not found: cgrp (mid G0)");
    in [proved (), proved (), proved ()] end;
  fun apart ths =
    let val indexes = map (fn th => distinct (op =) (map #2 (Term.add_var_names (Thm.prop_of th) []))) ths
    in forall (not o null) indexes andalso not (has_duplicates (op =) (flat indexes)) end;
  fun alike ths =
    forall (fn th => Thm.eq_thm_prop (apply2 Drule.zero_var_indexes (th, hd ths))) ths;
  val (given, made18) = in_table thrice ctxt;
  val _ = \<^assert> (made18 = 1);
  val anew = thrice (without_cache ctxt);
  val _ = \<^assert> (apart anew andalso alike (given @ anew));
  val _ =
    if apart given then ()
    else
      error ("The variable that a rule leaves has one index in two results of one record:\n" ^
        cat_lines (map (Thm.string_of_thm (Config.put show_question_marks true ctxt)) given));

  (*The options: the values of the options of session Concept that a search or its work reads
    are in the key (37.1 of CONCEPT_DESIGN_B_REASONING.md): the same goal under another value of
    one of them is searched again; under the same values it is given*)
  fun other_int option c = Config.put option (Config.get c option + 1) c;
  fun other_bool option c = Config.put option (not (Config.get c option)) c;
  val options =
    [("concept_fact_goal_limit", other_int Concept_Search.goal_limit),
     ("concept_fact_condition_solver_goal_limit",
       other_int Concept_Search.condition_solver_goal_limit),
     ("concept_fact_max_search_distance", other_int Concept_Search.max_search_distance),
     ("concept_fact_max_solution_number", other_int Concept_Search.max_solution_number),
     ("concept_fact_max_nesting_depth", other_int Concept_Search.max_nesting_depth),
     ("concept_fact_condition_solver_step_limit",
       other_int Concept_Type.condition_solver_step_limit),
     ("concept_selector_simp_step_limit", other_int Concept_Type.selector_simp_step_limit),
     ("concept_extraction_limit_in_nested",
       other_int Concept_Reasoner.extraction_limit_in_nested),
     ("concept_fact_instantiate_rule_variables",
       other_bool Concept_Search.instantiate_rule_variables),
     ("concept_fact_solver_in_simp", other_bool Concept_Search.solver_in_simp)];
  val _ = options |> List.app (fn (name, other) =>
    let
      val under_two = made_for [I, other];
      val under_one = made_for [other, other];
    in
      if under_two = 2 andalso under_one = 1 then ()
      else error ("The option " ^ name ^ ": " ^ string_of_int under_two ^
        " searches made under two values of it, " ^ string_of_int under_one ^
        " under one, not 2 and 1")
    end);
\<close>

text \<open>2. The three kinds of result, each given the second time as it is without the cache; 14. the
  same goals asked at once by several tasks: in a context where grp G is a concept fact.\<close>

lemma
  fixes G :: "'a grp" and H :: "'a set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val kinds =
      [("cgrp (center G)", "found: "), ("grp (sub G H)", "conditions [H"),
       ("cgrp (center G')", "no plan")];
    val _ = kinds |> List.app (fn (s, kind) =>
      let
        val ((r1, r2), n) = in_table (fn c => (shown c (searched c s), shown c (searched c s))) ctxt;
        val alone = shown ctxt (searched (without_cache ctxt) s);
      in
        if n = 1 andalso r1 = alone andalso r2 = alone andalso String.isSubstring kind alone then ()
        else error ("Case 2 on " ^ s ^ ": " ^ string_of_int n ^ " made\n" ^ r1 ^ "\n" ^ r2 ^
          "\n" ^ alone)
      end);

    (*3. The same goal with another max_leaps (max_distance 0, and none): not given; the first
      cuts the solutions by two unsafe rules (Search_Test), the second gives them*)
    fun within s d c =
      shown c (Concept_Search.search_with_counts {max_distance = d, closing = closing} c
        (S.goal c s));
    val ((r0, r1), n) =
      in_table (fn c => (within "cgrp (sub G H)" (SOME 0) c, within "cgrp (sub G H)" NONE c)) ctxt;
    val _ =
      if n = 2 andalso r0 <> r1 andalso
        (r0, r1) =
          (within "cgrp (sub G H)" (SOME 0) (without_cache ctxt),
           within "cgrp (sub G H)" NONE (without_cache ctxt))
      then ()
      else error ("Case 3, max_leaps: " ^ string_of_int n ^ " made\n" ^ r0 ^ "\n" ^ r1);
    (*3. One goal, grp (sub G H), with max_leaps 1, without conditions (none) and with them (the
      solution with a condition): not given, in either order*)
    fun unconditional c =
      (case Concept_Search.search_unconditional closing c (S.goal c "grp (sub G H)") of
        SOME _ => "found" | NONE => "none");
    val with_conditions = within "grp (sub G H)" (SOME 0);
    val alone = (unconditional (without_cache ctxt), with_conditions (without_cache ctxt));
    val ((u, w), n) = in_table (fn c => (unconditional c, with_conditions c)) ctxt;
    val ((w', u'), n') = in_table (fn c => (with_conditions c, unconditional c)) ctxt;
    val _ =
      if n = 2 andalso n' = 2 andalso (u, w) = alone andalso (u', w') = alone andalso u <> w
      then ()
      else error ("Case 3, unconditional: " ^ string_of_int n ^ ", " ^ string_of_int n' ^
        " made\n" ^ u ^ "\n" ^ w);

    (*14. Several tasks ask the same goals at once in one table: the results and the counts are
      those of the searches without the cache, every time*)
    val alone = map (fn s => shown ctxt (searched (without_cache ctxt) s)) goals;
    val _ = 1 upto 4 |> List.app (fn round =>
      let
        val together =
          #1 (in_table (fn c => Par_List.map (fn s => shown c (searched c s)) (goals @ goals)) ctxt);
      in
        if together = alone @ alone then ()
        else error ("Round " ^ string_of_int round ^ " of parallel searches differs:\n" ^
          cat_lines together)
      end);
    (*the goals have results of every kind here*)
    val _ = \<^assert> (exists (String.isPrefix "found") alone andalso exists (String.isPrefix "no plan") alone);
  \<close>
  show ?thesis ..
qed

end
