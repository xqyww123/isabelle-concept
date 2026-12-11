(*the cache of the searches on a rule set whose searches inside double at every level
  (WITH_CONCEPT_CACHE_PLAN.md, 8.1, item 8)*)
theory Search_Cache_Depth_Test
  imports Goal_Bound_Test Search_Cache_Test
begin

text \<open>pc_m and pc_m2 with the simp rules pp_m and pq_m, whose conditions the stand-in proves by
  a search: each goal m (pc Z) has two conditions, the closing of each starts a search for
  m (pc (pf Z)), and so on down to the depth bound.  Without the cache the searches double at
  every level; with it, the second condition of a level asks the search that the first one made,
  at the same start, and the searches made grow linearly with the depth bound.  The results and
  the goals are those without the cache.  Written to search_cache_depth_test.out.\<close>

lemma
  fixes S a :: "'a m"
  assumes s [concept_intro]: "m S"
  shows True
proof -
  ML_val \<open>
    val out_path =
      Path.append (Resources.master_directory \<^theory>) (Path.basic "search_cache_depth_test.out");
    val ctxt0 = \<^context>;
    val p1 =
      ctxt0 |> Simplifier.add_simp @{thm pp_m} |> Simplifier.add_simp @{thm pq_m}
      |> Simplifier.add_proc \<^simproc>\<open>gb_fact\<close>;
    val huge = 1000000000;
    fun run c =
      let
        val (r, {goals, ...}) =
          Concept_Search.search_with_counts {max_distance = NONE, closing = GBT_Cases.full} c
            (S.goal c "m (pc a)");
      in GBT_Cases.shown c r ^ "; goals " ^ string_of_int goals end;
    val rows =
      (1 upto 9) |> map (fn d =>
        let
          val c = GBT_Cases.bounded {goals = huge, closing_goals = huge, depth = d} p1;
          val _ = GBT.reset ();
          val (r, made) = in_table run c;
          val calls_with = GBT.calls ();
          val _ = GBT.reset ();
          val r' = run (without_cache c);
          val calls_without = GBT.calls ();
        in
          if r = r' then (made, calls_with, calls_without, r)
          else error ("8, the depth bound " ^ string_of_int d ^ ":\n" ^ r ^ "\n" ^ r')
        end);
    val _ =
      File.write out_path
        (cat_lines (map_index (fn (i, (made, calls_with, calls_without, r)) =>
          "depth bound " ^ string_of_int (i + 1) ^ ": searches made " ^ string_of_int made ^
          "; the stand-in: calls with the cache " ^ string_of_int calls_with ^ ", without " ^
          string_of_int calls_without ^ "; " ^ r) rows) ^ "\n");
    (*linear: each level adds the same number of searches made; without the cache the calls of
      the stand-in about double at each level*)
    val made = map #1 rows and without = map #3 rows;
    val steps = map2 (fn m => fn m' => m' - m) (take (length made - 1) made) (tl made);
    val _ = \<^assert> (length (distinct (op =) steps) = 1);
    val _ = \<^assert> (List.last without > 16 * List.last made);
  \<close>
  show ?thesis ..
qed


end
