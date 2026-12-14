(*the cache of the searches where goals are put aside because of goals under way around
  (WITH_CONCEPT_CACHE_PLAN.md, 8.1, item 10)*)
theory Search_Cache_Aside_Test
  imports Search_Cache_Nested_Test
begin

text \<open>Procedures of the user's simpset on terms w G H, each searching in the closing of its call,
  with conditions or without; two procedures of the selector Simpset on sgt G H and sgd G H.
  The exceptions that their searches raise are noted.  Each case has an outermost search O whose
  closing starts a search M, inside which a search I tells a goal of the form of O's goal (or of
  M's).  A search that is not kept must be made again where it is asked next.\<close>

consts wo :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  wi :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  wm :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  wmd :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  wm2 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  wi2 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  wk :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  wj :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  wmg :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  wq :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  wpp :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  sgt :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
  sgd :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"

axiomatization fo fg fgd mt mtd fe ff fq :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and mm :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
  where fo_o: "grp (sub G (if wo G H then core G else core G)) \<Longrightarrow> grp (fo G H)"
    and fo_s: "grp (sub G (core G)) \<Longrightarrow> grp (fo G H)"
    and mt_1: "grp (mm G (sgt G H)) \<Longrightarrow> grp (mt G H)"
    and mt_2: "grp (sub G (core G)) \<Longrightarrow> grp (mt G H)"
    and fg_o: "grp (sub G (if wm G H then core G else core G)) \<Longrightarrow> grp (fg G H)"
    and mtd_1: "grp (mm G (sgd G H)) \<Longrightarrow> grp (mtd G H)"
    and mtd_2: "grp (sub G (core G)) \<Longrightarrow> grp (mtd G H)"
    and fgd_o: "grp (sub G (if wmd G H then core G else core G)) \<Longrightarrow>
      grp (sub G (spin 0 (core G))) \<Longrightarrow> grp (fgd G H)"
    and fe_o: "grp (sub G (if wm2 G H then core G else core G)) \<Longrightarrow> grp (fe G H)"
    and ff_m: "grp (sub G (if wj G H then H else H)) \<Longrightarrow> grp (ff G H)"
    and ff_s: "grp (sub G (core G)) \<Longrightarrow> grp (ff G H)"
    and fq_p: "grp (sub G (if wpp G H then core G else core G)) \<Longrightarrow> grp (fq G H)"
    and fq_s: "grp (sub G (core G)) \<Longrightarrow> grp (fq G H)"

declare fo_o [concept_intro] and fo_s [concept_intro] and mt_1 [concept_intro]
  and mt_2 [concept_intro] and fg_o [concept_intro] and mtd_1 [concept_intro]
  and mtd_2 [concept_intro] and fgd_o [concept_intro]
  and fe_o [concept_intro] and ff_m [concept_intro] and ff_s [concept_intro]
  and fq_p [concept_intro] and fq_s [concept_intro]

ML \<open>
  fun cn name = Const (name, dummyT);
  fun grp_of t = cn \<^const_name>\<open>grp\<close> $ t;
  fun sub_if G b A = grp_of (cn \<^const_name>\<open>sub\<close> $ G $ (cn \<^const_name>\<open>If\<close> $ b $ A $ A));
  val exns = Unsynchronized.ref ([]: string list);
  (*the searches for each of mks G H, with conditions or without, in the closing of the call*)
  fun search_for unconditional mks ctxt ct =
    (case Thm.term_of ct of
      _ $ G $ H =>
        (mks |> List.app (fn mk =>
          let val goal = HOLogic.mk_Trueprop (Syntax.check_term ctxt (mk G H)) in
            (case
              Exn.result (fn () =>
                if unconditional then
                  ignore (Concept_Search.search_unconditional (Concept_Search.simplifier NONE)
                    ctxt goal)
                else
                  ignore (Concept_Search.search
                    {max_distance = NONE, closing = Concept_Search.simplifier NONE} ctxt goal)) ()
             of
              Exn.Res () => ()
            | Exn.Exn exn =>
                (if Exn.is_interrupt exn then ()
                 else Unsynchronized.change exns (cons (General.exnName exn));
                 Exn.reraise exn))
          end);
         NONE)
    | _ => NONE);
  fun app c G H = cn c $ G $ H;
  fun grp_app c G H = grp_of (app c G H);
\<close>

simproc_setup passive p_wo ("wo G H") = \<open>K (search_for false
  [fn G => fn H => sub_if G (app \<^const_name>\<open>wi\<close> G H) H])\<close>
simproc_setup passive p_wi ("wi G H") = \<open>K (search_for true [grp_app \<^const_name>\<open>fo\<close>])\<close>
simproc_setup passive p_wm ("wm G H") = \<open>K (search_for false [grp_app \<^const_name>\<open>mt\<close>])\<close>
simproc_setup passive p_wmd ("wmd G H") = \<open>K (search_for false [grp_app \<^const_name>\<open>mtd\<close>])\<close>
simproc_setup passive p_wm2 ("wm2 G H") = \<open>K (search_for false
  [fn G => fn H => sub_if G (app \<^const_name>\<open>wi2\<close> G H) H])\<close>
simproc_setup passive p_wi2 ("wi2 G H") = \<open>K (search_for false [grp_app \<^const_name>\<open>fe\<close>])\<close>
simproc_setup passive p_wk ("wk G H") = \<open>K (search_for false
  [fn G => fn H => sub_if G (app \<^const_name>\<open>wj\<close> G H) H])\<close>
simproc_setup passive p_wj ("wj G H") = \<open>K (search_for true [grp_app \<^const_name>\<open>ff\<close>])\<close>
simproc_setup passive p_wmg ("wmg G H") = \<open>K (search_for false
  [fn G => fn H => sub_if G (app \<^const_name>\<open>wq\<close> G H) H])\<close>
simproc_setup passive p_wq ("wq G H") = \<open>K (search_for true [grp_app \<^const_name>\<open>fq\<close>])\<close>
simproc_setup passive p_wpp ("wpp G H") = \<open>K (search_for false
  [fn G => fn H => sub_if G (app \<^const_name>\<open>wq\<close> G H) H,
   fn G => fn H => sub_if G (app \<^const_name>\<open>wmg\<close> G H) H])\<close>
simproc_setup passive p_sgt ("sgt G H") = \<open>K (search_for false [grp_app \<^const_name>\<open>fg\<close>])\<close>
simproc_setup passive p_sgd ("sgd G H") = \<open>K (search_for false [grp_app \<^const_name>\<open>fgd\<close>])\<close>

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (fn ctxt =>
  ctxt |> Simplifier.add_proc \<^simproc>\<open>p_sgt\<close> |> Simplifier.add_proc \<^simproc>\<open>p_sgd\<close>))\<close>

lemma
  fixes G :: "'a grp" and H :: "'a set"
  assumes g [concept_intro]: "grp G" and h: "H \<subseteq> mon.carrier (grp.mon G)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val ss10 =
      Simplifier.simpset_of
        (put_simpset HOL_basic_ss ctxt
         |> fold Simplifier.add_proc
          [\<^simproc>\<open>p_wo\<close>, \<^simproc>\<open>p_wi\<close>, \<^simproc>\<open>p_wm\<close>, \<^simproc>\<open>p_wmd\<close>,
           \<^simproc>\<open>p_wm2\<close>, \<^simproc>\<open>p_wi2\<close>, \<^simproc>\<open>p_wk\<close>, \<^simproc>\<open>p_wj\<close>,
           \<^simproc>\<open>p_wmg\<close>, \<^simproc>\<open>p_wq\<close>, \<^simproc>\<open>p_wpp\<close>]
         |> Simplifier.add_simps @{thms if_cancel subset_refl});
    fun in10 c = Concept_Type.note_call_simpset ss10 (put_simpset ss10 c);
    fun outer s c =
      shown c (Concept_Search.search_with_counts
        {max_distance = NONE, closing = Concept_Search.simplifier NONE} (in10 c) (S.goal c s));
    fun outer_unc s c =
      (case
        Concept_Search.search_unconditional (Concept_Search.simplifier NONE) (in10 c) (S.goal c s)
       of SOME _ => "found" | NONE => "none");
    (*made after fs, made after fs and f*)
    fun more fs f = made_by ctxt (fs @ [f]) - made_by ctxt fs;
    fun same_as_alone name fs =
      let
        val (rs, _) = in_table (fn c => map (fn f => f c) fs) ctxt;
        val rs' = map (fn f => f (without_cache ctxt)) fs;
      in if rs = rs' then () else error (name ^ ":\n" ^ cat_lines rs ^ "\n" ^ cat_lines rs') end;
    fun expect name b = if b then () else error name;

    (*10. I (without conditions) puts aside a goal of the form of O's and gives its result: M,
      around it, is not kept; nor is I*)
    val O_b = outer "grp (sub G (if wo G H then core G else core G))";
    val M_b = outer "grp (sub G (if wi G H then H else H))";
    val I_b = outer_unc "grp (fo G H)";
    val _ = expect "10, M kept around I that put aside a goal of O" (more [O_b] M_b >= 1);
    val _ = expect "10, I kept" (more [O_b] I_b >= 1);
    val _ = expect "10, M given from outside" (more [M_b] M_b = 0);
    val _ = same_as_alone "10, O, M, I" [O_b, M_b, I_b];

    (*10. I, started where M tells a goal and gives it its form, puts aside a goal of O's form and
      gives up; M puts its goal aside and is solved by another rule: M is not kept*)
    val O_c = outer "grp (sub G (if wm G H then core G else core G))";
    val M_c = outer "grp (mt G H)";
    val _ = exns := [];
    val _ = expect "10, M kept after I gave up" (more [O_c] M_c >= 1);
    val _ = expect "10, I gave up" (member (op =) (! exns) "GIVE_UP");
    val _ = same_as_alone "10, O, M after a give-up" [O_c, M_c];

    (*10. The same, but after I has put aside the goal, the run of the selector Simpset around I
      reaches its bound and gives no result: M goes on, and is not kept*)
    val O_d = outer "grp (sub G (if wmd G H then core G else core G))";
    val M_d = outer "grp (mtd G H)";
    val _ = exns := [];
    val n_d = more [O_d] M_d;
    val _ = expect ("10, M kept after the unit around I stopped: " ^ string_of_int n_d ^ "; " ^
      commas (! exns) ^ "; " ^ O_d (without_cache ctxt) ^ "; M alone: " ^ M_d (without_cache ctxt) ^
      "; I alone: " ^ outer "grp (fgd G H)" (without_cache ctxt) ^ "; " ^
      string_of_int (made_by ctxt [O_d]) ^ " " ^ string_of_int (made_by ctxt [M_d]))
      (n_d >= 1);
    val _ = expect "10, the unit around I stopped" (member (op =) (! exns) "EXCEEDED");
    val _ = same_as_alone "10, O, M after a unit stopped" [O_d, M_d];

    (*10. I, started in a closing of M, puts aside a goal of O's form and gives up; the solver
      swallows it, and M leaves the condition: M is not kept*)
    val O_e = outer "grp (sub G (if wm2 G H then core G else core G))";
    val M_e = outer "grp (sub G (if wi2 G H then H else H))";
    val _ = exns := [];
    val _ = expect "10, M kept after a solver swallowed a give-up" (more [O_e] M_e >= 1);
    val _ = expect "10, I gave up in a closing" (member (op =) (! exns) "GIVE_UP");
    val _ = same_as_alone "10, O, M after a swallowed give-up" [O_e, M_e];

    (*10. I puts aside a goal of the form of M's alone, which is right around it: M is kept, and
      given from outside*)
    val O_f = outer "grp (sub G (if wk G H then H else H))";
    val M_f = outer "grp (sub G (if wj G H then H else H))";
    val _ = expect "10, M not kept where I put aside a goal of M's alone" (more [O_f] M_f = 0);
    val _ = same_as_alone "10, O, M" [O_f, M_f];

    (*10. Three levels, the innermost given a record: the forms of the record join the books of
      M and of O.  The record of I has the form of P's goal; P starts M and O inside it: neither
      is given there*)
    val I_g = outer_unc "grp (fq G H)";
    val O_g = outer "grp (sub G (if wmg G H then H else H))";
    val M_g = outer "grp (sub G (if wq G H then H else H))";
    val P = outer "grp (sub G (if wpp G H then core G else core G))";
    val _ = expect "10, I not given inside O and M" (more [I_g] O_g < made_by ctxt [O_g]);
    val _ = expect "10, M kept" (more [I_g, O_g] M_g = 0);
    val _ = expect "10, O kept" (more [I_g, O_g] O_g = 0);
    val _ = expect "10, M or O given where a form of I's record is under way" (more [I_g, O_g] P >= 3);
    val _ = same_as_alone "10, I, O, P" [I_g, O_g, P];
  \<close>
  show ?thesis ..
qed

end
