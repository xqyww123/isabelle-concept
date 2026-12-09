(*An attribute that changes the concept data of a proof context, concept_intro or
  extract_concepts, takes the table of the concept cache out of the context it gives
  (WITH_CONCEPT_CACHE_PLAN.md 6.2).  The counts go to attribute_table_test.out next to this
  theory*)
theory Attribute_Table_Test
  imports Concept.Concept
begin

concept 'a amon = carrier :: "'a set" + one :: 'a + assumes unit: "one \<in> carrier"

axiomatization ak :: "'a \<Rightarrow> 'a amon" and af :: "'a \<Rightarrow> 'a amon"
  where ak_amon: "amon (ak x)" and af_amon: "amon (af x)"

declare ak_amon [concept_intro]

ML \<open>
  val out_path =
    Path.append (Resources.master_directory \<^theory>) (Path.basic "attribute_table_test.out");
  val _ = File.write out_path "";
  fun out s = File.append out_path (s ^ "\n");
  (*the searches made by f on ctxt that the cache did not give*)
  fun made_by f ctxt =
    let val made = Unsynchronized.ref 0
    in f (Concept_Search.count_made_for_tests made ctxt); ! made end;
  fun wrapped f ctxt = #1 (Concept.with_concept_cache (fn c => fn () => (f c, c)) ctxt ());
  fun search ctxt s =
    ignore (Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt
      (Syntax.read_prop ctxt s));
  (*the context that the attribute name on th gives*)
  fun attributed name th ctxt =
    let val src = Attrib.check_src ctxt (Token.make_src (name, Position.none) [])
    in #2 (Thm.proof_attributes [Attrib.attribute ctxt src] th ctxt) end;
  (*in a wrapping table: f, then two searches for one goal in the context that f gives*)
  fun twice_after f =
    wrapped (fn c =>
      let val c' = f c
      in search c' "amon (ak (0::nat))"; search c' "amon (ak (0::nat))" end);
  fun check name b = if b then () else error ("attribute table test: " ^ name);
\<close>

lemma True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val n = made_by (twice_after I) ctxt;
    val n_intro = made_by (twice_after (attributed "concept_intro" @{thm af_amon})) ctxt;
    val n_extract =
      made_by (twice_after (attributed "extract_concepts" @{thm af_amon [of "0::nat"]})) ctxt;
    val _ =
      out ("two searches for one goal in a wrapping table: " ^ string_of_int n ^
        " made; after concept_intro " ^ string_of_int n_intro ^ "; after extract_concepts " ^
        string_of_int n_extract);
    val _ = check "the second search is given in the table" (n = 1);
    val _ = check "after concept_intro both searches are made" (n_intro = 2);
    val _ = check "after extract_concepts both searches are made" (n_extract = 2);
  \<close>
  show ?thesis ..
qed

end
