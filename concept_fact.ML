(*  Title:      concept_fact.ML

The upper file of concept_fact: the entrance for goals that must leave no condition, and the
solver concept_condition of the selector Simpset on it; the tactic concept_fact, which may
instantiate the schematic variables of the conclusion of its subgoal from the concept facts that
the proof has, with the solver concept_fact of the simpset of the theory, and the proof method
concept_fact on it; the attribute [[concept_fact "P"]], and name_of, which prints it for a
proposition; the decision on the host premise of an instance; whether the rules of a context
cover a lemma; the post-processing of a template instance.  This attribute and of_concept have
the same entrance, prove_proposition.  It reads the text of the proposition and proves that by
prove_prop.  The fact trigger of Sledgehammer offers the results of the same search to MePo.
*)

signature CONCEPT_FACT =
sig
  type found = Concept_Search.found
  val trace: bool Config.T
  val search: {max_distance: int option, closing: Concept_Search.closing} -> Proof.context ->
    term -> found Concept_Reasoner.result
  val prove: Proof.context -> found -> thm
  val unconditional_fact: Concept_Search.closing -> Proof.context -> term -> thm option
  val bounded_simplifier: Proof.context -> Concept_Search.closing
  val solver_in_simp: bool Config.T
  val given_facts: theory -> string -> thm list -> thm Seq.seq
  val has_schematic_fact: theory -> term -> bool
  val concept_fact_tac:
    {instantiate: bool, conditions: bool, max_distance: int option, warn_goal_limit: bool} ->
    Proof.context -> int -> tactic
  val concept_fact_solver: {instantiate: bool} -> Simplifier.solver
  val prove_prop: Proof.context -> term * Position.T -> thm
  val prove_proposition: Proof.context -> string * Position.T -> thm
  val name_of: Proof.context -> term -> string
  val trigger: Sledgehammer_MePo.trigger
  val host_premise: theory -> {host: term, conditions: term list} -> thm option
  type rule = Concept_Search.rule
  datatype covering = Not_Covered | No_Rule | By_Rules of rule list
  val covering: Proof.context -> thm -> covering
  (*the field post_processing of Concept.template_rules*)
  val post_processing: Proof.context -> thm -> morphism
end;

structure Concept_Fact: CONCEPT_FACT =
struct

structure Intro = Concept_Reasoner;

type found = Concept_Search.found;

val trace = Concept_Type.trace;
val search = Concept_Search.search;



(** what a search finds, as a theorem **)

val prove = Concept_Search.prove;

(*what a search without conditions proves; stopped: what is done with the way where the counter
  of goals stops it*)
fun unconditional_proof stopped closing ctxt goal =
  (case Concept_Search.unconditional_with_way closing ctxt goal of
    (Intro.Found {value, ...}, _) => SOME (prove ctxt value)
  | (Intro.Failed Intro.Stopped, way) => (stopped way; NONE)
  | (Intro.Failed _, _) => NONE);

fun unconditional_fact closing = unconditional_proof (K ()) closing;

(*the closing of the call sites that bound it: the simplifier, within the steps of
  concept_fact_condition_solver_step_limit*)
fun bounded_simplifier ctxt =
  Concept_Search.simplifier (SOME (Config.get ctxt Concept_Type.condition_solver_step_limit));


(*f with the premises asms of a subgoal, each assumed as it stands (A |- A) by Thm.assume_hyps,
  as rules_of_prem of the simplifier assumes a premise; only such a premise counts as assumed by
  the simplifier (Raw_Simplifier.assumed_prems), so the masks of what the handler concept writes
  for it hold and a search reads it.  Not the prems of a focus: Assumption.assume_hyps makes
  their outer quantifiers schematic*)
fun assuming f asms ctxt =
  let val (prems, ctxt') = fold_map Thm.assume_hyps asms ctxt in (prems, f prems ctxt') end;

(*the premises of a subgoal, assumed: they go through assumption destruction into a context of
  the call, and they are the premises in force at the entrance of its search*)
val with_assumed =
  assuming (fn prems =>
    Intro.destruct_assms {safe_intro = false, notation = false, masked_entries = false}
      Intro.Internal_Call prems
    #> Concept_Search.with_premises prems);

(*The table of the concept cache of a call on a subgoal.  with_assumed puts the premises of the
  subgoal into the intro table unmasked: where it has any, the call runs without a table (4.11
  of the plan of the cache).  Else its searches share one table, a new one where none is open
  (4.10)*)
fun with_assumed_cache subgoal f ctxt x =
  if null (Logic.strip_assums_hyp subgoal) then f (Concept.tactic_entry ctxt) x
  else Intro.without_cache_where true f ctxt x;

(*the premises of a subgoal, assumed as simp and auto assume the premises of a subgoal before
  they rewrite its conclusion (mut_impc0 of the simplifier): each goes to the handlers of the
  simpset, where the handler concept decides what the package does with it, while the
  simplifier has no premise yet; then all become premises of the simplifier, in their order,
  which a search reads as premises in force.  The rewrite rules made of the premises are
  dropped.  They are premises of the simplifier in the context of the search only, not of the
  simpset in which the call closes its conditions (the contextual simpset, kept here first:
  Concept_Type.keep_contextual_simpset); its simplifier assumes them from the subgoal of a
  condition and makes their rules.  Were they premises of that simpset too, HOL's arithmetic
  would prove an equation among them True from its copy there, and no rule would be made of
  it*)
val assumed_by_simp =
  assuming (fn prems =>
    Concept_Type.keep_contextual_simpset
    #> fold (fn prem => #2 o Simplifier.mksimps_context prem) prems
    #> Simplifier.add_prems prems);

(*the handler concept_normalize of the type layer: it assumes the premises of a rule as simp
  assumes those of a subgoal, to close the conditions of the steps it takes on the rule*)
val _ =
  Theory.setup (Context.theory_map (Simplifier.map_simpset
    (Simplifier.add_mksimps_handler (Concept_Type.normalize_handler assumed_by_simp))));

(*how a call closes the conditions of its search, in the context of the search, and how it
  assumes the premises of its subgoal: it gives them assumed, and the context.  from_simp:
  whether its goal comes from simp, as the solver concept_fact gets it*)
type how =
 {closing: Proof.context -> Concept_Search.closing,
  assume: cterm list -> Proof.context -> thm list * Proof.context,
  from_simp: bool};

(*the context of the search on the goal of a call: goal_from_simp on it alone, so that what the
  call does around that search, the instantiations and the forms that it makes, never sees it*)
fun search_context ({from_simp, ...}: how) = Config.put Concept_Search.goal_from_simp from_simp;



(** the solver of the selector Simpset; a subgoal closed without conditions **)

(*a concept fact is searched without conditions; what the search proves closes the subgoal*)
fun solve_fact_tac stopped closing ctxt goal i =
  (case unconditional_proof stopped closing ctxt goal of
    SOME th => resolve_tac ctxt [th] i
  | NONE => no_tac);

(*concept_condition, a solver of the selector Simpset.  It closes a condition that
  Concept_Type.is_concept_condition takes, which the
  subgoaler of the selector Simpset hands it as written, by a search without conditions, whose
  own conditions the simplifier closes within its bound; it rewrites nothing, so a concept fact
  inside a proposition that the selector Simpset rewrites stays as it is*)
val concept_condition =
  Simplifier.mk_solver "concept_condition" (fn ctxt => SUBGOAL (fn (goal, i) =>
    if Concept_Type.is_concept_condition ctxt goal
    then solve_fact_tac (K ()) (bounded_simplifier ctxt) ctxt goal i
    else no_tac));

val _ =
  Theory.setup (Context.theory_map
    (Concept_Type.map_selector_simpset (Simplifier.add_unsafe_solver concept_condition)));

(*the option of the solver concept_fact, concept_fact_solver_in_simp: declared in
  concept_search.ML, whose cache keys its value*)
val solver_in_simp = Concept_Search.solver_in_simp;

(*A subgoal whose conclusion has no schematic variable and that is a concept fact, or concludes
  one, closed by a search without conditions in the context that the caller hands over.  The
  premises of the subgoal are assumed as the caller says (how): at the solvers as simp assumes
  those of a subgoal (assumed_by_simp), so the handler concept treats them as it treats the
  premises of every simplification.  Nothing is instantiated; a schematic type variable stays as
  it is, since an entry is matched against the goal.  stopped: as for unconditional_proof*)
fun unconditional_tac stopped (how as {closing, assume, ...}: how) ctxt =
  SUBGOAL (fn (goal, i) =>
    let
      val thy = Proof_Context.theory_of ctxt;
      val concl = Logic.strip_assums_concl goal;
    in
      if Term.exists_subterm is_Var concl then no_tac
      else if is_some (Intro.dest_fact thy goal) then
        solve_fact_tac stopped (closing ctxt) (search_context how ctxt) goal i
      else if is_some (Intro.dest_fact thy concl) then
        Concept_Type.FOCUS_PREMS (fn {context = ctxt', asms, concl, ...} =>
          let val ctxt'' = #2 (assume asms ctxt')
          in
            solve_fact_tac stopped (closing ctxt'') (search_context how ctxt'')
              (Thm.term_of concl) 1
          end) ctxt i
      else no_tac
    end);



(** a subgoal with its parameters and premises **)

(*A subgoal in a context that fixes its schematic variables and its parameters, with its
  premises assumed: they are the outermost hypotheses in force and premises of the subgoal of
  every condition.  assume: how they are assumed, with_assumed at the method and the attribute,
  assumed_by_simp at the solvers.  fixed: the context that fixes the schematic variables; thaw,
  thaw_thm: back from there*)
type subgoal_context =
 {fixed: Proof.context, context: Proof.context, params: (string * cterm) list,
  asms: cterm list, prems: thm list, concl: term, thaw: term -> term, thaw_thm: thm -> thm};

fun subgoal_context assume ctxt subgoal : subgoal_context =
  let
    val {context = ctxt1, fix, thaw, thaw_thm, ...} = Concept_Type.fix_schematics ctxt [subgoal];
    val ((params, body), ctxt2) =
      Variable.focus_cterm NONE (Thm.cterm_of ctxt1 (fix subgoal))
        (Variable.set_bound_focus true ctxt1)
      ||> Variable.restore_bound_focus ctxt1;
    val asms = Drule.strip_imp_prems body;
    val (prems, ctxt3) = assume asms ctxt2;
  in
    {fixed = ctxt1, context = ctxt3, params = params, asms = asms,
     prems = prems, concl = Thm.term_of (Drule.strip_imp_concl body), thaw = thaw,
     thaw_thm = thaw_thm}
  end;

(*A theorem R1 ==> ... ==> Rr ==> C of the context of a subgoal as the rule
  lifted R1 ==> ... ==> lifted Rr ==> subgoal (the five steps of 7.1 of the B plan, without the
  last).  A condition comes back in HHF normal form, under the parameters and premises of the
  subgoal.  The variables of the subgoal come back as they were; those of the theorem get
  indexes above maxidx, applied to the parameters as Thm.lift_rule applies those of a rule.  The
  order of the steps is that of Subgoal.retrofit, but a parameter is bound by the name of its
  binder, not of its free variable (a counter under bound_focus): where the proposition is in
  HHF normal form the attribute gives back the conclusion as lifted here*)
fun lift_to_subgoal maxidx
    ({fixed, context = ctxt3, params, asms, thaw_thm, ...}: subgoal_context) th =
  let
    val idx = maxidx + 1;
    (*lift_import would leave out the variables of the conclusion, in Subgoal.retrofit those of the
      goal state*)
    fun over_params th =
      Drule.lift_all ctxt3 (fold_rev (Thm.all_name ctxt3) params (Thm.cprop_of th)) th
      |> Drule.forall_elim_list (map #2 params);
    (*the variables of the theorem start from index 0, as those of a rule that the user applies*)
    val th' = th |> Raw_Simplifier.norm_hhf ctxt3 |> over_params |> Drule.zero_var_indexes;
    val ((rule_inst, th''), ctxt4) = Subgoal.lift_import idx [] th' ctxt3;
    val (conditions, th''') = Subgoal.lift_subgoals ctxt4 params asms th'';
  in
    th'''
    |> Drule.implies_intr_list asms
    |> fold_rev Thm.forall_intr_name params
    |> Drule.implies_intr_list conditions
    |> fold_rev (Thm.forall_intr o #1) rule_inst
    |> fold (Thm.forall_elim o #2) rule_inst
    |> thaw_thm
    |> Thm.adjust_maxidx_thm idx
    |> singleton (Variable.export ctxt4 fixed)
  end;

(*the rule of a search in the context of a subgoal, lifted to the subgoal; closing: of the
  conditions, in that context.  With the way that Concept_Search.search_with_way gives, and
  report, which traces the result when taken, showing the schematic variables as written*)
fun proved_in {max_distance, maxidx} closing
    (sc as {context = ctxt3, concl, thaw, ...}: subgoal_context)
    : thm Intro.result * Intro.entry list * (unit -> unit) =
  let
    val (result, way, report) =
      Concept_Search.search_with_way {max_distance = max_distance, closing = closing ctxt3}
        ctxt3 concl;
  in
    ((case result of
      Intro.Failed failure => Intro.Failed failure
    | Intro.Found {value = found, cut_short} =>
        Intro.Found
         {value = lift_to_subgoal maxidx sc (prove ctxt3 found), cut_short = cut_short}),
      way, fn () => report thaw)
  end;

(*the conditions closed by the simplifier within its bound, the premises assumed as the method
  assumes them; with the table of the concept cache that with_assumed_cache gives*)
fun prove_subgoal args ctxt subgoal =
  with_assumed_cache subgoal
    (fn ctxt' => proved_in args bounded_simplifier o subgoal_context with_assumed ctxt')
    ctxt subgoal;

(*the states in which a rule lifted to the subgoal i replaces it by its conditions; match: no
  schematic variable of the state is instantiated*)
fun compose ctxt match subgoal rule i st =
  Thm.bicompose (SOME ctxt) {flatten = true, match = match, incremented = false}
    (false, rule, Thm.nprems_of rule - Logic.count_prems subgoal) i st;



(** what the user is told about the limit on the goals of a call **)

fun gave_up searching = "gave up after " ^ searching;

(*outputs: what the caller hands to the user*)
fun stopped_collecting outputs searching =
  "stopped collecting alternative solutions after " ^ searching ^ ", so " ^ outputs ^
  " may not be the weakest and may thus be unprovable";

(*what happened, one of the two above; the rules that may loop, the likely reason; and last how to
  raise the limit*)
fun at_goal_limit ctxt way happened =
  let val n = Config.get ctxt Concept_Search.goal_limit in
    happened ("searching " ^ string_of_int n ^ (if n = 1 then " goal" else " goals")) ^
    Concept_Search.may_loop ctxt way ^
    "\nIf you are sure that a larger search is needed, increase the limit by \
      \\"declare [[concept_fact_goal_limit = " ^ string_of_int (2 * n) ^ "]]\""
  end;

(*the rule of a search on a subgoal, and what the user is told of the limit, where the position
  is visible*)
fun told {warn_goal_limit} ctxt (result, way) =
  let
    fun warn happened =
      if warn_goal_limit andalso Context_Position.is_visible ctxt
      then warning ("Tactic concept_fact " ^ at_goal_limit ctxt way happened)
      else ();
  in
    (case result of
      Intro.Found {value, cut_short} =>
        (if cut_short then warn (stopped_collecting "the proof obligations it outputs")
         else ();
         SOME value)
    | Intro.Failed Intro.Stopped => (warn gave_up; NONE)
    | Intro.Failed _ => NONE)
  end;

(*what the user is told where the counter of goals stops a search without conditions*)
fun told_stopped args ctxt way = ignore (told args ctxt (Intro.Failed Intro.Stopped, way));



(** instantiation from facts **)

(*the concept facts on C that the conclusion of a fact gives along parent edges and views, itself
  first: each as the fact, its proposition with its theorem made where it is asked for, the
  structure given and the steps (Concept_Package.by_steps)*)
fun given_on thy C (fact as (prop, _)) =
  (case Intro.dest_fact thy (Logic.strip_imp_concl prop) of
    SOME (D, _, u) =>
      Concept_Package.along_parent_edges_to thy C (D, u)
      |> map (fn (_, w, steps) => (fact, w, steps))
  | NONE => []);

(*a theorem as such a fact*)
fun fact_of th = (Thm.prop_of th, K th);

(*what the facts of one source give on C, in their order, those given by fewer rules first*)
fun candidates thy C facts =
  maps (given_on thy C) facts |> sort (int_ord o apply2 (length o #3));

(*the same as theorems, each made when it is pulled*)
fun given_facts thy C facts =
  Seq.of_list (candidates thy C (map fact_of facts))
  |> Seq.map (fn ((_, th), _, steps) => Concept_Package.by_steps thy steps (th ()));

(*A state with terms carried behind its premises, each as a premise TERM t: what instantiates
  the state instantiates them*)
fun carrying ctxt ts st =
  fold (fn t => Thm.permute_prems 0 1 o Thm.implies_intr (Thm.cterm_of ctxt (Logic.mk_term t)))
    ts st;

(*the n terms that a state carries, as they are now, and the state without them*)
fun carried n st =
  funpow_yield n (fn st' =>
      let
        val last_first = Thm.permute_prems 0 ~1 st';
        val ct = Thm.dest_arg (Thm.cprem_of last_first 1);
      in (ct, Thm.implies_elim last_first (Drule.mk_term ct)) end)
    st
  |>> rev;

(*"?x := t" for each of the schematic variables vars that has become another term t*)
fun assignments ctxt vars ts =
  (vars ~~ ts) |> map_filter (fn (v, t) =>
    if t aconv Var v then NONE
    else
      SOME (quote (Syntax.string_of_term ctxt (Var v) ^ " := " ^ Syntax.string_of_term ctxt t)))
  |> commas;

(*the line of the trace on a goal: each instantiation with the fact that it comes from*)
fun instantiation_line goal items =
  let
    val n = length items;
    val found =
      if n = 1 then "1 instantiation is found: "
      else string_of_int n ^ " instantiations are found, in this order: ";
  in
    "concept_fact: the goal " ^ quote goal ^
    " is proved by instantiating its schematic variables; " ^ found ^
    space_implode "; "
      (map (fn (assigned, fact) => assigned ^ " from the fact " ^ quote fact) items)
  end;

(*The states in which the subgoal i of st is closed by instantiating its schematic variables
  (3.4 to 3.6 of the design of goal instantiation).  A state comes from a concept fact without
  premises of a source, or from what such a fact gives along parent edges and views, by
  resolution: no search runs.  The sources, in this order: the premises of the subgoal, from the
  first; the premises of the simplifier, in their order; the stated concept facts of the context
  of the subgoal (those that came into assumption destruction, their parts and the forms of
  either), newest first; the other concept facts of that context, which assumption destruction
  gave, newest first.  Within a source the facts given by fewer rules come first, and a fact as
  it came in comes before its form.  For each of them the goal is tried as it is written, and
  then through its form where the two differ; the form of the goal is made once, when the first
  of them has no more states for the goal as written.  Only a fact that could unify with the
  goal is carried along its rules.  A source is read only when the states of those before it are
  used up.  Each state once.  A state carries the schematic variables of the subgoal through its
  resolution, so its values, and what the trace says of it, are read off that state.
  Behind them, with prove, come the concept facts with premises of the context of the subgoal, in
  the same order.  Resolution with the conclusion of such a fact gives values alone, to the
  schematic variables and with them to the type variables in their types, to no others.  Where it
  leaves a variable of the goal open, the premises of the fact that have such a variable are
  closed by facts at hand, the first one first, each in the state that the one before has left:
  a concept fact by a fact without premises, as here, any other by the solver that looks up
  facts.  The subgoal at the values, each instance once, is then closed by prove.
  A state that does not satisfy fits is left out.
  Under the trace the whole sequence is made and said, so every search of prove is made.  It ends:
  the facts, also along parent edges and views, are finitely many, each has finitely many states,
  the unifier being bounded (unify_search_bound), and each search has its limit of goals*)
fun instantiations fits prove assume ctxt i st
    (sc as {context = ctxt', asms, prems, concl, thaw, ...}: subgoal_context) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val subgoal = Thm.term_of (Thm.cprem_of st i);
    val goal = thaw concl;
    val (C, _, t) = the (Intro.dest_fact thy goal);
    fun assumed ths () = map fact_of (filter Thm.no_prems ths);
    fun in_context premises stated () =
      Intro.context_facts {stated = stated, premises = premises} ctxt' C;
    fun facts premises =
      (if premises then [] else [assumed prems, assumed (Simplifier.prems_of ctxt)]) @
        map (in_context premises) [true, false]
      |> map (fn source => Lazy.lazy (candidates thy C o source))
      |> Seq.of_list |> Seq.maps (Seq.of_list o Lazy.force);
    (*carried through the compositions: those of the goal, then those that only its premises
      have*)
    val vars =
      rev ([] |> Term.add_vars (Logic.strip_assums_concl subgoal) |> Term.add_vars subgoal);
    val show = Syntax.string_of_term ctxt';
    (*a state whose subgoal i is the goal in one writing, a goal on the structure s*)
    fun writing s st' =
      {structure_term = s, maxidx = Thm.maxidx_of st', state = carrying ctxt (map Var vars) st'};
    (*the goal after the step C t' ==> C t by the equation of its form*)
    val through_form =
      Lazy.lazy (fn () =>
        (case Option.mapPartial Intro.form_equation (Intro.form_of_goal ctxt' concl) of
          SOME eq =>
            let
              val eq' = Lazy.force eq;
              val ct = Thm.rhs_of eq';
              val step = Thm.implies_intr ct (Thm.equal_elim (Thm.symmetric eq') (Thm.assume ct));
              val (_, _, s) = the (Intro.dest_fact thy (thaw (Thm.term_of ct)));
            in
              compose ctxt true subgoal (lift_to_subgoal (Thm.maxidx_of st) sc step) i st
              |> Seq.list_of |> map (writing s)
            end
        | NONE => []));
    (*a premise of a fact, the subgoal j of a state, closed by a fact at hand; the trace says
      nothing of it*)
    fun close_premise j st' =
      let val prem = Thm.prem_of st' j in
        if is_some (Intro.dest_fact thy (Logic.strip_assums_concl prem)) then
          instantiations fits NONE assume (Config.put trace false ctxt) j st'
            (subgoal_context assume ctxt prem)
        else
          Concept_Search.distinct_states I
            (Simplifier.solver ctxt Concept_Search.lookup_solver j st')
      end;
    (*of the n premises of a fact, the subgoals from j on, those closed that have a variable
      without a value, in the conclusion or in a premise of their own; the premises of the
      subgoal, which stand before these, do not count*)
    fun close_premises (0, _) st' = Seq.single st'
      | close_premises (n, j) st' =
          let
            val prem = Thm.prem_of st' j;
            val own =
              Logic.strip_assums_concl prem :: drop (length asms) (Logic.strip_assums_hyp prem);
            val values = drop (Thm.nprems_of st' - length vars) (Thm.prems_of st');
          in
            if null (inter (op =) (fold Term.add_vars own []) (fold Term.add_vars values []))
            then close_premises (n - 1, j + 1) st'
            else close_premise j st' |> Seq.maps (close_premises (n - 1, j))
          end;
    (*the states that a fact gives for the goal in one writing, each with what the trace says of
      it: those in which a fact without premises closes the goal; with premises, st at the values
      of vars*)
    fun resolved premises ((prop, th), w, steps) {structure_term = s, maxidx, state = st'} =
      if not (Term.could_unify (s, thaw w)) then Seq.empty
      else
        let val rule = lift_to_subgoal maxidx sc (Concept_Package.by_steps thy steps (th ())) in
          compose ctxt false (Thm.term_of (Thm.cprem_of st' i)) rule i st'
          |> Seq.maps (fn st'' =>
            close_premises (Thm.nprems_of st'' - Thm.nprems_of st' + 1, i) st'')
          |> Seq.filter fits
          |> Seq.map (fn result =>
            let val (values, closed) = carried (length vars) result in
              (if premises then Drule.infer_instantiate_types ctxt (vars ~~ values) st else closed,
                fn () => (assignments ctxt' vars (map Thm.term_of values), show (thaw prop)))
            end)
        end;
    val written = writing t st;
    fun by_facts premises =
      facts premises |> Seq.maps (fn fact =>
        Seq.append (resolved premises fact written)
          (Seq.make (fn () =>
            Seq.pull
              (Seq.maps (resolved premises fact) (Seq.of_list (Lazy.force through_form))))));
    val results =
      Seq.append (by_facts false)
        (case prove of
          SOME tac =>
            by_facts true |> Concept_Search.distinct_states #1
            |> Seq.maps (fn (st', said) => tac i st' |> Seq.map (rpair said))
        | NONE => Seq.empty)
      |> Concept_Search.distinct_states #1;
  in
    if Config.get ctxt trace then
      let
        val (sts, items) = split_list (map (apsnd (fn said => said ())) (Seq.list_of results));
        val _ = if null items then () else tracing (instantiation_line (show goal) items);
      in Seq.of_list sts end
    else Seq.map #1 results
  end;



(** the tactic **)

(*the state in HHF normal form, as Subgoal.focus makes it*)
fun normal_state ctxt st =
  st |> Thm.solve_constraints |> Thm.transfer' ctxt |> Raw_Simplifier.norm_hhf_protect ctxt;

(*What simp rewrites, where a subgoal is a condition of a rewrite rule that simp tries; else
  nothing.  Simp proves the conditions on the instance of the rule, conditions ==> lhs == rhs, or
  conditions ==> R lhs rhs for a rule of a registered relation R, where lhs and R are those of
  the term; the conclusion of a goal state is protected*)
fun rewritten ctxt st =
  (case Thm.concl_of st of
    \<^Const_>\<open>Pure.eq _ for lhs _\<close> => [lhs]
  | concl =>
      (case Cong_Entailment.read_statement ctxt concl of
        SOME (R, (lhs, _)) => [R, lhs]
      | NONE => []));

(*The subgoal i by a search in the context of the subgoal, where its schematic variables are
  fixed: the way of a subgoal that may leave conditions, and of one whose conclusion is a
  concept fact with a schematic variable (3.1 of the design of goal instantiation).  First the
  search on the goal as it stands, which instantiates nothing; where that proves it without
  conditions, that is the only result.  Else, with instantiate, the instantiations from facts;
  and then, where conditions may be left, the result of that search: its conditions become
  subgoals, under the parameters and premises of the subgoal.  Without instantiate the search on
  the goal as it stands is all, as HOL's safe solver proves by matching.  instantiate is given
  only for a conclusion that is a concept fact (fact_tac).  What the search on the goal as it
  stands has to say of finding no plan, or of giving up at the counter of goals, is said only
  where no instantiation proves the subgoal either, when the call has failed; what it says of
  collecting alternative solutions, in front of the result that it gives.  That the counter has
  stopped a search at the values of a fact with premises is not said.
  For a condition of a rewrite rule with a schematic variable that is the rule's own, a fact in
  hand that gives the goal as it stands takes the place of that search.  Such a condition asks
  for some value, and the search would prove it for every value.  Simp asks it wherever the rule
  matches, so with a search there one rule marked [simp] by mistake would bring a library to a
  stop; it must stay harmless.  At any condition of a rewrite rule, a state in which the term
  that simp rewrites has changed is left out: simp drops the rule proved for another term, and
  takes no state behind it*)
fun general_tac {instantiate, conditions, max_distance, warn_goal_limit}
    (how as {closing, assume, from_simp}: how) ctxt i raw_st =
  let val st = normal_state ctxt raw_st in
    if i < 1 orelse i > Thm.nprems_of st then Seq.empty
    else
      let
        val subgoal = Thm.term_of (Thm.cprem_of st i);
        val maxidx = Thm.maxidx_of st;
        val sc as {context = ctxt', concl, ...} = subgoal_context assume ctxt subgoal;
        val term = if instantiate andalso from_simp then rewritten ctxt st else [];
        val has_variable_of_rule =
          not (null term) andalso
          not (subset (op =) (Term.add_vars (Logic.strip_assums_concl subgoal) [],
            fold Term.add_vars term []));
        fun fits st' = null term orelse eq_list Envir.aeconv (term, rewritten ctxt st');
        (*the search on the goal as it stands, as proved_in gives it*)
        val (result, way, report) =
          if conditions then proved_in {max_distance = max_distance, maxidx = maxidx} closing sc
          else if has_variable_of_rule then
            ((case Concept_Search.fact_in_hand ctxt' concl of
                SOME (_, th) =>
                  Intro.Found
                    {value = lift_to_subgoal maxidx sc (Lazy.force th), cut_short = false}
              | NONE => Intro.Failed Intro.No_Plan),
             [], K ())
          else
            (case
              Concept_Search.unconditional_with_way (closing ctxt') (search_context how ctxt') concl
             of
              (Intro.Found {value, cut_short}, way) =>
                (Intro.Found
                  {value = lift_to_subgoal maxidx sc (prove ctxt' value), cut_short = cut_short},
                 way, K ())
            | (Intro.Failed failure, way) => (Intro.Failed failure, way, K ()));
        fun told' () = told {warn_goal_limit = warn_goal_limit} ctxt (result, way);
        (*the subgoal at the values of a fact with premises, by the search as any other.  None
          inside a search, where the instance of the fact whose premise is being closed is the
          goal under way: a search for it gives up, and that ends the whole application of the
          solver*)
        val prove =
          if Concept_Search.inside_search ctxt then NONE
          else
            SOME (general_tac
              {instantiate = false, conditions = false, max_distance = max_distance,
               warn_goal_limit = false} how ctxt);
        fun instantiated () =
          if instantiate then instantiations fits prove assume ctxt i st sc else Seq.empty;
        fun composed rule =
          Seq.make (fn () =>
            (ignore (told' ());
             Seq.pull (compose ctxt true subgoal rule i st) |> tap (Option.app (fn _ => report ()))));
      in
        (case result of
          Intro.Found {value = rule, ...} =>
            if Thm.nprems_of rule = Logic.count_prems subgoal then composed rule
            else Seq.append (instantiated ()) (composed rule)
        | Intro.Failed failure =>
            Seq.make (fn () =>
              (case Seq.pull (instantiated ()) of
                NONE =>
                  (ignore (told' ());
                   if conditions andalso failure = Intro.Not_Concept_Goal andalso Config.get ctxt trace
                   then tracing ("concept_fact: the goal " ^
                     quote (Syntax.string_of_term ctxt' (#thaw sc concl)) ^ " is not a concept fact")
                   else report ();
                   NONE)
              | some => some)))
      end
  end;

(*the conclusion of a proposition is a concept fact with a schematic variable*)
fun has_schematic_fact thy prop =
  let val concl = Logic.strip_assums_concl prop in
    Term.exists_subterm is_Var concl andalso is_some (Intro.dest_fact thy concl)
  end;

(*the same of the subgoal i*)
fun instantiable ctxt st i =
  i >= 1 andalso i <= Thm.nprems_of st andalso
  has_schematic_fact (Proof_Context.theory_of ctxt) (Logic.nth_prem (i, Thm.prop_of st));

(*The subgoal i by concept_fact.  conditions: the conditions that are left become subgoals;
  else the subgoal is closed.  instantiate: the schematic variables of its conclusion may be
  instantiated; without it nothing of the state is instantiated.  A subgoal that may leave
  conditions, and one whose conclusion is a concept fact with a schematic variable, go to
  general_tac; one to be closed whose conclusion has no schematic variable, which is nearly
  every one that a solver gets, takes the direct way*)
fun fact_tac {instantiate, conditions, max_distance, warn_goal_limit} (how: how) ctxt i st =
  let val schematic = instantiable ctxt st i in
    if conditions orelse schematic then
      general_tac
        {instantiate = instantiate andalso schematic, conditions = conditions,
         max_distance = max_distance, warn_goal_limit = warn_goal_limit}
        how ctxt i st
    else
      unconditional_tac (told_stopped {warn_goal_limit = warn_goal_limit} ctxt) how ctxt i st
  end;

(*the conditions closed by the simplifier within its bound and the premises assumed, as by the
  method; with the table of the concept cache that with_assumed_cache gives.  max_distance acts
  only on the search with conditions; warn_goal_limit on both*)
fun concept_fact_tac args ctxt =
  SUBGOAL (fn (subgoal, i) =>
    with_assumed_cache subgoal
      (fn ctxt' =>
        fact_tac args {closing = bounded_simplifier, assume = with_assumed, from_simp = false}
          ctxt' i)
      ctxt);



(** the solver concept_fact **)

(*concept_fact, a solver of the simpset of the theory: the simp of the user closes a subgoal
  that is a concept fact, and proves the concept condition of a rule; it rewrites nothing.  The
  search is one without conditions, in the context that the simplifier hands over: there it
  finds what the searches around this simplification tell it, and what it raises goes through to
  them.  Its conditions are closed by the simplifier without a bound of steps of its own: its
  steps are steps of the simplification that called the solver, and count where that one counts.
  The simpset has it twice: as an unsafe solver, which instantiates the schematic variables of a
  conclusion, and as a safe one, which does not, as HOL's safe solver: that one proves such a
  conclusion only where it holds as it stands.  The last subgoal of a safe simplification, as in
  auto, sees the safe solvers alone.  Where the package makes a form with the simpset of the
  user, the unsafe one takes no subgoal whose conclusion has a schematic variable, as
  concept_condition takes none (the owner, 2026-12-05): there it is unconditional_tac*)
fun concept_fact_solver {instantiate} =
  Simplifier.mk_solver "concept_fact" (fn ctxt =>
    let
      val how =
        {closing = K (Concept_Search.simplifier NONE), assume = assumed_by_simp, from_simp = true};
    in
      if not (Config.get ctxt solver_in_simp) then K no_tac
      else if instantiate andalso Concept_Type.making_form ctxt then
        unconditional_tac (K ()) how ctxt
      else
        fact_tac
          {instantiate = instantiate, conditions = false, max_distance = NONE,
           warn_goal_limit = false} how ctxt
    end);

val _ =
  Theory.setup (Context.theory_map (Simplifier.map_simpset
    (Simplifier.add_safe_solver (concept_fact_solver {instantiate = false}) #>
     Simplifier.add_unsafe_solver (concept_fact_solver {instantiate = true}))));



(** the proof method **)

(*instantiating unless "(no_inst)" is given*)
val _ =
  Theory.setup
    (Method.setup \<^binding>\<open>concept_fact\<close>
      (Scan.lift
        (Args.mode "no_inst" -- Scan.option (Args.$$$ "distance" |-- Args.colon |-- Parse.nat)) >>
        (fn (no_inst, max_distance) => fn ctxt =>
          SIMPLE_METHOD'
            (concept_fact_tac
              {instantiate = not no_inst, conditions = true, max_distance = max_distance,
               warn_goal_limit = true}
              ctxt)))
      "proof of a concept fact from the intro table");



(** the attribute concept_fact **)

(*The proposition of a text: what a user writes, or what name_of prints at any of its levels*)
val read_prop = Concept_Type.read_text Roundtrip_Syntax.read_prop Syntax.read_prop;

(*The text by which a proof refers to the theorem of a proposition: the attribute on the
  proposition, printed so that read_prop reads it back in this context.  Where no text reads
  back, the text is the dummy fact, and the proof with it fails*)
fun name_of ctxt prop =
  (case Concept_Type.text_of Roundtrip_Syntax.string_of_prop ctxt prop of
    SOME text => "[[concept_fact " ^ Symbol_Pos.quote_string_qq text ^ "]]"
  | NONE => "[[]]");

(*conditions ==> P for the proposition P, which is written at pos.  P is proved in its HHF normal
  form, as the proof method proves a subgoal, and comes back as it was written.  P may have
  premises: they are premises of the subgoal of every condition.  The schematic variables of P
  stay.  A condition that is left is in HHF normal form, under the parameters and premises of the
  normal form of P.  The theorem is proved in the context as it is, so it may have hypotheses*)
fun prove_prop ctxt (prop, pos) =
  let
    fun fail reason =
      error ("concept_fact could not prove " ^ quote (Syntax.string_of_term ctxt prop) ^
        Position.here pos ^ reason);
    (*P == its HHF normal form, which is what the proof method would get as a subgoal*)
    val hhf = Raw_Simplifier.rewrite_wrt ctxt true Drule.norm_hhf_eqs (Thm.cterm_of ctxt prop);
    val subgoal = Thm.term_of (Thm.rhs_of hhf);
    val (result, way, report) =
      prove_subgoal {max_distance = NONE, maxidx = Term.maxidx_of_term prop} ctxt subgoal;
  in
    (case result of
      Intro.Found {value, cut_short} =>
        (if cut_short andalso Context_Position.is_visible ctxt then
          warning
            ("concept_fact " ^
              at_goal_limit ctxt way
                (stopped_collecting "the premises of the theorem it returns"))
         else ();
         (*behind the conditions that are left, P as it was written*)
         Conv.fconv_rule
           (Conv.concl_conv (Thm.nprems_of value - Logic.count_prems subgoal)
             (K (Thm.symmetric hhf))) value |> tap (fn _ => report ()))
    | Intro.Failed Intro.No_Plan => (report (); fail "")
    | Intro.Failed Intro.Stopped => fail (": it " ^ at_goal_limit ctxt way gave_up)
    | Intro.Failed Intro.Not_Concept_Goal =>
        fail
          (if null (Logic.strip_assums_hyp subgoal) then ": it is not a concept fact"
           else ": its conclusion is not a concept fact"))
  end;

(*the same for the proposition of a text: what the attribute gives*)
fun prove_proposition ctxt (text, pos) = prove_prop ctxt (read_prop ctxt text, pos);

val _ =
  Theory.setup
    (Attrib.setup \<^binding>\<open>concept_fact\<close>
      (Scan.lift (Parse.input Parse.embedded) >> (fn source =>
        Thm.rule_attribute [] (fn context => fn _ =>
          prove_proposition (Context.proof_of context)
            (Syntax.implode_input source, Input.pos_of source))))
      "the theorem of a proposition that concept_fact proves");



(** the fact trigger of Sledgehammer **)

local

structure MePo = Sledgehammer_MePo;

(*Only a new predicate or view can make a structure with an old head interesting again.  The
  subterms of the goal ts are scanned; a term of an earlier fact is tested as it stands*)
fun structure_terms ctxt initial news new rels ts fact_ts =
  let
    val thy = Proof_Context.theory_of ctxt;
    val reconsider = exists (fn c => is_some (Concept.concept_of_predicate thy c) orelse
      is_some (Concept_Type.view_concept thy c)) news;
    fun needed c = new c orelse reconsider andalso Symtab.defined rels c;
    fun structure_term t =
      let
        fun structure_type () = Sign.of_sort thy (fastype_of t, \<^sort>\<open>concept\<close>);
        fun named c = needed c andalso structure_type () andalso not (Term.is_open t);
      in
        (case Term.head_of t of
          Const (c, _) => named c
        | Free (x, _) => named x
        | Bound _ => false
        | _ => (initial orelse reconsider) andalso not (Term.is_open t) andalso structure_type ())
      end;
    fun take_term t = structure_term t ? Termset.insert t;
    fun extra (c, ps) =
      let
        fun instance p = Const (c, Sign.const_instance thy (c, MePo.typargs_of_ptype p));
        (*a constant however defined, taken where it is a structure term; a fixed variable or
          a pseudo-constant of MePo is no constant*)
        val constants = map_filter (try instance) ps;
        val fixed = if Variable.is_fixed ctxt c then
            the_list (Option.map (pair c #> Free) (Variable.default_type ctxt c))
          else [];
      in fold take_term (constants @ fixed) end;
  in
    Termset.build (Concept_Type.fold_goal_subterms ctxt structure_term Termset.insert ts #>
      fold take_term fact_ts #>
      (if reconsider then Symtab.fold extra rels
       else fold (fn c => extra (c, Symtab.lookup_list rels c)) news))
    |> Termset.dest
  end;

(*the closed structure terms of a proposition, in beta-eta normal form, applications alone if
  compound: of a structure type, without bound or schematic term variables, every free variable
  fixed*)
fun closed_structure_terms ctxt compound t =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun applied (_ $ _) = true
      | applied _ = false;
    fun closed u =
      (not compound orelse applied u) andalso not (Term.is_open u) andalso
      Sign.of_sort thy (fastype_of u, \<^sort>\<open>concept\<close>) andalso
      not (Term.exists_subterm is_Var u) andalso
      forall (Variable.is_fixed ctxt o #1) (Term.add_frees u []);
  in Concept_Type.fold_goal_subterms ctxt closed cons [Envir.beta_eta_contract t] [] end;

fun proposition C t = HOLogic.mk_Trueprop (Concept_Type.holds C t);

fun fits thy T c = Sign.typ_instance thy (T, domain_type (Sign.the_const_type thy c));

(*A refinement can declare a view without owning a type.  Start at the relevant views
  of each major projection, then follow just the declared paths, never restarting at
  the same type.  A projected term is new if any path to it is new; a major projection is new
  with its term, never by its view.  A term of fresh_terms is new, and so is what is walked
  from it*)
fun projections thy initial param_index new rels fix fresh_terms ts =
  let
    val relevant = Symtab.defined rels;
    val declared = Symtab.keys rels |> map_filter (Concept_Type.view_concept thy)
      |> distinct (op =);
    fun follows (Const (c, _) $ _) = relevant c orelse is_some (Concept_Type.major_view thy c)
      | follows _ = false;
    fun put fresh u = Termtab.map_default (u, false) (fn b => b orelse fresh);
    fun new_view v = new v andalso is_none (Concept_Type.major_view thy v);
    fun visit fresh (_, u, steps: Concept_Package.step list) =
      put (fresh orelse exists (exists new_view o #3) steps) u;
    fun major fresh u =
      fold (fn u =>
        let fun paths C = fold (visit fresh) (Concept_Package.along_parent_edges follows thy (C, u))
        in put fresh u #> fold paths (filter (fits thy (fastype_of u)) declared) end)
      (u :: Concept_Type.up_major_chain thy u);
    fun start t =
      let fun named c = if relevant c then major (new c) (fix t) else I in
        (case Term.head_of t of
          Const (c, _) => named c
        | Free (x, _) => named x
        | Var ((x, i), _) => if i = param_index then named x else major initial (fix t)
        | _ => major initial (fix t))
      end;
  in Termtab.build (fold start ts #> fold (major true o fix) fresh_terms) end;

fun trigger_goals ctxt new rels structures =
  let
    val thy = Proof_Context.theory_of ctxt;
    val base = Concept_Type.base_name thy;
    fun concepts es = distinct (op =) (map #concept (es: Intro.entry list));
    val arbitrary = concepts (Intro.arbitrary_structure_rules ctxt);
    fun parents C =
      if C = base then [C]
      else (case Concept_Package.major_kind thy C of
        Concept_Package.Major P => C :: parents P | _ => [C, base]);
    fun possible C = C :: Concept_Package.rows_in_search thy C;
    fun targets (u, fresh) =
      let
        val matches = fits thy (fastype_of u);
        fun entries v = Intro.structure_entry_seq ctxt (proposition base v) |> Seq.list_of;
        val form = Concept_Type.selector_form ctxt u;
        val keyed =
          concepts (entries u @ (if u aconv form then [] else entries form)) |> filter matches;
        (*Every direct target was already tried when the head became relevant.*)
        val direct = maps parents keyed;
        fun wanted C = Symtab.defined rels C andalso (fresh orelse new C) andalso
          not (member (op =) direct C);
        val goals = (if fresh then direct else []) @
          filter wanted (maps possible (keyed @ filter matches arbitrary));
      in fold (fn C => Termset.insert (proposition C u)) goals end;
  in Termset.dest (Termset.build (Termtab.fold targets structures)) end;

(*Rule and equation hypotheses, and premises explicitly consumed by a closing.  The
  final theorem of the derivation is only made for an accepted candidate.*)
fun dependencies ({derivation, closed}: found) =
  let
    fun theorem th = fold Termset.insert (Thm.hyps_of th);
    fun equation eq = fold (theorem o Lazy.force) (the_list eq);
    fun closing th = theorem th #> fold Termset.insert (Thm.prems_of th);
    fun premise (Intro.Concept {hyps, ...}) = fold (fn {simp, ...} => equation simp) hyps
      | premise (Intro.Remaining {simp, closed, ...}) =
          equation simp #> fold closing (the_list closed);
    fun solution (Intro.Solution {rule, premises, ...}) =
      theorem (Lazy.force rule) #> fold premise premises;
  in
    Termset.build
      (Inttab.fold (fold solution o #solutions o #2) (#goals derivation) #> fold closing closed)
  end;

fun assuming_goal ctxt asms = #2 (with_assumed asms ctxt) |> Concept.tactic_entry;

fun result ctxt goal =
  (case search {max_distance = NONE, closing = bounded_simplifier ctxt} ctxt goal of
    Intro.Failed _ => NONE
  | Intro.Found {value, ...} => SOME value);

(*The name states the premises that the proof uses and the goal, not the conditions that are
  left: as a premise, a condition can change which solutions tie.  So the theorem is the one
  that the attribute gives (lift_to_subgoal), and prop is its proposition up to the indexes of
  type variables*)
fun offer original fixed ctxt prems maxidx thaw thaw_thm goal =
  let
    fun candidate used context value =
      let
        val {conditions, proof} = Concept_Search.tidy context value;
        val premises = map Thm.term_of used;
        val query = Logic.list_implies (premises, goal);
        fun lift c =
          Logic.list_implies (premises, Drule.norm_hhf (Proof_Context.theory_of context) c);
        val prop =
          Logic.list_implies (map lift conditions, query)
          |> Term_Subst.zero_var_indexes |> Logic.incr_indexes ([], maxidx + 1) |> thaw;
        val thm =
          Lazy.map
            (lift_to_subgoal maxidx
              {fixed = fixed, context = context, params = [], asms = used, prems = [],
               concl = goal, thaw = thaw, thaw_thm = thaw_thm})
            proof;
        val name = Lazy.lazy (fn () => name_of original (thaw query));
      in
        {prop = prop, thm = thm, name = fn () => Lazy.force name,
          stature = (ATP_Problem_Generate.Global, ATP_Problem_Generate.General), apart = NONE}
      end;
    fun found value =
      let
        val used = if null prems then []
          else filter (Termset.member (dependencies value) o Thm.term_of) prems;
      in
        if exists (fn ct => Envir.aeconv (Thm.term_of ct, goal)) used then NONE
        else if length used = length prems then SOME (candidate used ctxt value)
        else
          (*the search of the replay, whose choice of rules can differ under fewer premises*)
          let val ctxt' = assuming_goal fixed used
          in Option.map (candidate used ctxt') (result ctxt' goal) end
      end;
  in Option.mapPartial found (result ctxt goal) end;

(*Whether a fact of the proof or of this theory states a concept fact, premises included, up to
  beta-eta and the names of variables.  MePo gives such a fact the weight of a candidate with the
  same statement, or more; only an abstraction that eta-contraction removes can make it lighter,
  where the goal has none.  A fact of another theory does not count: it can weigh less, and the
  statement would be lost*)
fun stated_in thy facts =
  let
    val statement = Sledgehammer_Fact.normalize_vars o Envir.beta_eta_contract;
    val here = Context.theory_long_name thy;
    fun add (_, th) =
      if Thm.theory_long_name th = here andalso
        is_some (Concept_Type.dest_fact thy (Thm.concl_of th))
      then Termset.insert (statement (Thm.prop_of th)) else I;
    val statements = Lazy.lazy (fn () => Termset.build (fold add facts));
  in fn prop => Termset.member (Lazy.force statements) (statement prop) end;

(*A chained fact without schematic variables counts as a premise of the goal.  The closed
  compound structure terms of an accepted fact are new in the call after the round that accepted
  it, unless an earlier call walked them, and are afterwards taken as terms of the goal are,
  without their atomic subterms*)
fun generate ({new_consts = [], new_accepted = [], ...}: MePo.trigger_input) = []
  | generate ({ctxt, hyp_ts, concl_t, new_consts, rel_consts, accepted, new_accepted, facts}:
      MePo.trigger_input) =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun chained ((_, (ATP_Problem_Generate.Chained, _)), th) =
          let val t = Thm.prop_of th in if Term.is_schematic t then NONE else SOME t end
      | chained _ = NONE;
    val hyps = hyp_ts @ map_filter chained facts;
    (*structure terms in beta-eta normal form, so that every writing of a goal gives the same ones*)
    val ts = map Envir.beta_eta_contract (concl_t :: hyps);
    val i = fold Term.maxidx_term ts ~1 + 1;
    val initial = null accepted;
    val new = Symtab.defined (Symtab.make_set new_consts);
    fun fact_terms compound =
      maps (closed_structure_terms ctxt compound o Thm.prop_of o #2);
    val taken = fact_terms true new_accepted;
    (*accepted is new_accepted, last first, before the facts that earlier rounds accepted*)
    val earlier =
      if null new_consts andalso null taken then []
      else fact_terms true (drop (length new_accepted) accepted);
    val terms =
      if null new_consts then []
      else structure_terms ctxt initial new_consts new rel_consts ts earlier;
    (*what earlier calls walked: the closed structure terms of the goal and the terms of the
      earlier facts along major parents, else what a first call walks under the constants that
      were relevant before, from the terms inside untried ones*)
    val fresh_terms =
      if null taken then []
      else
        let
          fun along_major u = fold Termset.insert (u :: Concept_Type.up_major_chain thy u);
          val known =
            Termset.build
              (fold along_major (maps (closed_structure_terms ctxt false) ts @ earlier));
          val untried = filter_out (Termset.member known) taken |> distinct (op aconv);
        in
          if null untried then []
          else
            let
              val old = fold Symtab.delete_safe new_consts rel_consts;
              val relevant = Symtab.defined old;
              fun inside s = exists (Term.exists_subterm (fn u => u aconv s)) untried;
              val walked =
                structure_terms ctxt true (Symtab.keys old) relevant old ts earlier
                |> filter inside |> projections thy true i relevant old I [];
            in filter_out (Termtab.defined walked) untried end
        end;
    fun candidates ctxt0 () =
      let
        (*in HHF, as the attribute assumes them*)
        val prems = filter_out Term.is_open hyps |> map (Drule.norm_hhf thy)
          |> distinct (op aconv) |> map (Concept_Type.schematic_params ctxt i);
        val all = prems @ terms @ fresh_terms;
        val {fix, thaw, thaw_thm, context, ...} = Concept_Type.fix_schematics ctxt0 all;
        val assumed = map (Thm.cterm_of context o fix) prems;
        val ctxt' = assuming_goal context assumed;
        val candidate =
          offer ctxt context ctxt' assumed (fold Term.maxidx_term all ~1) thaw thaw_thm;
        val stated = stated_in thy facts;
      in
        projections thy initial i new rel_consts fix fresh_terms terms
        |> trigger_goals ctxt' new rel_consts
        (*where the goal is stated, an offer with premises would say less*)
        |> filter_out (stated o thaw)
        |> map_filter (Option.join o try candidate)
        |> filter_out (stated o #prop)
      end;
  in
    if null terms andalso null fresh_terms then []
    else Intro.without_cache_where true candidates
      (ctxt |> Context_Position.set_visible false |> Config.put trace false
        |> Config.put Intro.extraction_trace false) ()
  end;

in

val trigger = these o try generate;
val _ = Theory.setup (Context.theory_map (MePo.add_trigger "concept_fact" trigger));

end;


(** the host premise of an instance **)

(*w1 ==> ... ==> wn ==> C ?S where the conditions w1 ... wn that the user wrote give the host
  C S without leaving a condition; their variables come back schematic.  The conditions are
  assumed: they are the premises in force at the entrance of the search.  The context is made
  from the theory, so no fact of a context and no option of one decides*)
fun host_premise thy {host, conditions} =
  let
    val ctxt0 = Proof_Context.init_global thy;
    val ctxt = fold Proof_Context.augment (host :: conditions) ctxt0;
    val assumed = map (Thm.cterm_of ctxt) conditions;
    val (prems, ctxt1) = fold_map Thm.assume_hyps assumed ctxt;
    val ctxt' =
      ctxt1
      |> fold (fn prem =>
        Intro.destruct_assms {safe_intro = false, notation = false, masked_entries = false}
          Intro.Host_Premise [prem]) prems
      |> Concept_Search.with_premises prems;
  in
    unconditional_fact (bounded_simplifier ctxt') ctxt' host
    |> Option.map
        (Drule.implies_intr_list assumed #> singleton (Variable.export ctxt ctxt0) #>
          Drule.zero_var_indexes)
  end;



(** whether the rules of a context cover a lemma **)

type rule = Concept_Search.rule;

(*What proves the conclusion of a lemma from its premises.
  Not_Covered: nothing without a condition left; also where the goal limit stops the search.
  No_Rule: the proof takes no rule: the conclusion is at hand, or the definitions give it.
  By_Rules: every rule that the proof takes, each once (Concept_Search.rules_taken): those that
  the search applies, from the conclusion down; then those that the traversal of the first
  premise has applied on the way to the facts at hand that the proof uses.  Other rules that
  acted on that premise are not among them, nor is what the simplifier closes a condition
  with*)
datatype covering = Not_Covered | No_Rule | By_Rules of rule list;

(*Whether the rules of ctxt0 cover the lemma th0, a theorem in rule form that is not registered
  there.  Its variables are fixed, its premises assumed, and its conclusion is searched without
  conditions, within the limits of ctxt0.  The premises are only given (give_premises): a lemma
  that is used backwards has them proved as goals, by the search or by the simplifier, so none
  is ever a fact at hand on which a rule acts forwards.  Where premises are only given, no
  closing takes a hypothesis of a condition apart either, so a proof that needs that is not
  found.
  The first premise of a lemma that is written concept_extraction
  (Concept_Reasoner.rule_attribute) is the fact that the lemma takes apart.  So where the search
  above proves nothing, there is a second one for such a lemma, in which that premise comes in as
  a condition of host_premise does and the rules act on it.  Nothing is printed but the traces
  that the options ask for*)
fun covering ctxt0 th0 =
  let
    val lemma = Conv.fconv_rule Drule.beta_eta_conversion (Thm.transfer' ctxt0 th0);
    fun extraction () = Intro.rule_attribute ctxt0 lemma = SOME Intro.Concept_Extraction;
    (*the rules of the proof; none where nothing is proved.  apart: whether the first premise is
      taken apart.  The call runs without a table of the concept cache, since the premises change
      the tables of the context (with_assumed_cache)*)
    fun rules_taken {apart} =
      Intro.without_cache_where true (fn ctxt => fn () =>
        let
          val ((_, [th]), ctxt1) = Variable.import true [lemma] ctxt;
          val (prems, ctxt1') = fold_map Thm.assume_hyps (Thm.cprems_of th) ctxt1;
          val (first, others) = if apart then chop 1 prems else ([], prems);
          val (way_to, ctxt2) =
            ctxt1'
            |> Intro.take_premises_apart first
            ||> Intro.give_premises others
            ||> Concept_Search.with_premises prems;
        in
          Concept_Search.search_unconditional (bounded_simplifier ctxt2) ctxt2 (Thm.concl_of th)
          |> Option.map (Concept_Search.rules_taken ctxt2 way_to)
        end) (Context_Position.set_visible false ctxt0) ();
  in
    (case rules_taken {apart = false} of
      NONE => if extraction () then rules_taken {apart = true} else NONE
    | taken => taken)
    |> (fn NONE => Not_Covered | SOME [] => No_Rule | SOME rules => By_Rules rules)
  end;



(** the post-processing of a template instance **)

(*each concept premise of th without a schematic term variable that the search proves, removed:
  concept_fact_tac at it as a subgoal of th, the last first; with the positions of those
  removed, from 1*)
fun remove_proved_premises ctxt th =
  let
    val thy = Proof_Context.theory_of ctxt;
    val tac =
      concept_fact_tac
        {instantiate = false, conditions = false, max_distance = NONE, warn_goal_limit = false}
        ctxt;
    fun remove (i, prem) (th', removed) =
      if Intro.is_concept_premise thy prem andalso not (Term.exists_subterm is_Var prem) then
        (case Seq.pull (tac i th') of
          SOME (th'', _) => (th'', i :: removed)
        | NONE => (th', removed))
      else (th', removed);
  in fold_rev remove (map_index (fn (k, prem) => (k + 1, prem)) (Thm.prems_of th)) (th, []) end;

(*The morphism for a template instance inst in ctxt, applied by the template rules package to
  inst and to the values of its attribute list.  It maps inst to its post-processed form, made
  once, and every other theorem to itself.  On inst: 1. remove_proved_premises; 2. the writing
  with the selector Simpset, where it may change the theorem (may_rewrite, or an extended rule);
  3. the premises that became True pruned; 4. the tags of Rule_Cases kept in step, and the name
  hint.  A term that the selector Simpset may rewrite is written under the premises that step 1
  leaves, as the arguments of a copy are; with them held only where needed
  (Concept_Type.held_if_needed)*)
fun post_processing ctxt inst =
  let
    fun may_rewrite t =
      Concept_Type.selector_has_extended_rule ctxt orelse Concept_Type.may_rewrite ctxt t;
    val removal = Lazy.lazy (fn () => remove_proved_premises ctxt inst);
    val processed = Lazy.lazy (fn () =>
      let
        val (th1, removed) = Lazy.force removal;
        val th2 =
          if may_rewrite (Thm.prop_of th1) then Concept_Type.selector_simplify_fixed ctxt th1
          else th1;
        val (th3, true_at) = Concept_Type.prune_true_premises ctxt th2;
        val left = subtract (op =) removed (1 upto Thm.nprems_of inst);
        val fills = map (rpair ~1) (removed @ map (nth left) true_at);
      in
        if null fills andalso Thm.eq_thm_prop (th3, inst) then inst
        else Rule_Attributes.keep_cases ctxt inst fills th3 |> Concept_Package.save_hint inst
      end);
    fun term t =
      if not (may_rewrite t) then t
      else
        let
          val prems = Thm.cprems_of (#1 (Lazy.force removal));
          fun pass held ctxt' =
            the_single
              (Concept_Type.selector_simplify_terms ctxt' (if held then prems else []) [t]);
        in if null prems then pass true ctxt else Concept_Type.held_if_needed pass ctxt end;
  in
    Morphism.morphism "Concept_Fact.post_processing"
     {binding = [], typ = [], term = [K term],
      fact = [K (map (fn th => if Thm.eq_thm_prop (th, inst) then Lazy.force processed else th))]}
  end;

end;
