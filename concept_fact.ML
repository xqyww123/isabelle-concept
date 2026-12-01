(*  Title:      concept_fact.ML

The upper file of concept_fact: the entrance for goals that must leave no condition, and the
two simprocs on it, concept_condition of the selector Simpset and concept_fact of the simpset
of the theory; the proof method concept_fact and its tactic; the attribute
[[concept_fact "P"]], whose entrance prove_proposition is that of the attribute of_concept too,
and name_of, which prints that attribute for a proposition; the decision on the host premise of
an instance.  Not yet: the trigger of Sledgehammer.
*)

signature CONCEPT_FACT =
sig
  type found = Concept_Search.found
  val trace: bool Config.T
  val search: {max_distance: int option, closing: Concept_Search.closing} -> Proof.context ->
    term -> found Concept_Reasoner.result
  val prove: Proof.context -> found -> thm
  val unconditional_fact: Concept_Search.closing -> Proof.context -> term -> thm option
  val concept_fact_tac: {max_distance: int option, warn_goal_limit: bool} ->
    Proof.context -> int -> tactic
  val prove_proposition: Proof.context -> string * Position.T -> thm
  val name_of: Proof.context -> term -> string
  val host_premise: theory -> {host: term, conditions: term list} -> thm option
end;

structure Concept_Fact: CONCEPT_FACT =
struct

structure Intro = Concept_Reasoner;

type found = Concept_Search.found;

val trace = Concept_Type.trace;
val search = Concept_Search.search;



(** what a search finds, as a theorem **)

val prove = Concept_Search.prove;

fun unconditional_fact closing ctxt goal =
  Option.map (prove ctxt) (Concept_Search.search_unconditional closing ctxt goal);

(*the closing of the call sites that bound it: the simplifier, within the steps of
  concept_fact_condition_solver_step_limit*)
fun bounded_simplifier ctxt =
  Concept_Search.simplifier (SOME (Config.get ctxt Concept_Type.condition_solver_step_limit));


(** the two simprocs **)

(*A concept fact is searched without conditions in the context that the simplifier hands over,
  unchanged: there the search finds what the searches around this simplification tell it, and
  what it raises goes through to them.  What the search proves rewrites to True*)
fun fact_proc closing ctxt ct =
  unconditional_fact (closing ctxt) ctxt (HOLogic.mk_Trueprop (Thm.term_of ct))
  |> Option.map (fn th => th RS @{thm Eq_TrueI});

(*concept_condition, in the selector Simpset: the conditions of its rules are facts of the base
  concept, and the simplifier closes the conditions of that search within its bound*)
val _ =
  Theory.setup (fn thy =>
    let val base = Concept_Type.base_name thy in
      Context.theory_map
        (Concept_Type.map_selector_simpset
          (Simplifier.add_proc
            (Simplifier.make_simproc (Proof_Context.init_global thy)
             {name = "concept_condition", kind = Simplifier.Simproc,
              lhss =
                [Concept_Package.holds base
                  (Var (("x", 0), domain_type (Sign.the_const_type thy base)))],
              proc = K (fact_proc bounded_simplifier), identifier = []}))) thy
    end);

(*concept_fact, in the simpset of the theory: a concept fact that a search without conditions
  proves rewrites to True.  So the simp of the user closes a subgoal that is a concept fact, and
  proves the concept condition of a rule.  The conditions of that search are closed by the
  simplifier without a bound of steps of its own: its steps are steps of the simplification
  that called the simproc, and count where that one counts.  So the simp of the user closes
  them as it would close them itself, and a bounded simplification of the package (a fact that
  comes into a context) stays within its bound.
  One simproc serves every concept, as those of the record package serve every record: its
  pattern is every proposition of HOL, and the search refuses at once what is no concept fact.
  It has a name of its own, so "simproc del: concept_fact" removes it*)
val concept_fact_proc = fact_proc (K (Concept_Search.simplifier NONE));

val _ =
  Theory.setup
    (Named_Target.theory_map
      (#2 o Simplifier.define_simproc
       {passive = false, name = \<^binding>\<open>concept_fact\<close>, kind = Simplifier.Simproc,
        lhss = [Free ("P", HOLogic.boolT)], proc = K concept_fact_proc, identifier = []}));



(** a subgoal with its parameters and premises **)

(*The theorem lifted R1 ==> ... ==> lifted Rr ==> subgoal for a subgoal with parameters,
  premises and schematic variables (the five steps of 7.1 of the B plan, without the last).
  The premises of the subgoal are assumed: they go through assumption destruction into a
  context of this call, and they are the premises in force at the entrance of the search, so
  the outermost hypotheses in force and premises of the subgoal of every condition.  A
  condition that is left comes back in HHF normal form, under the parameters and premises of
  the subgoal.  The variables of the subgoal come back as they were; those that the rules leave
  get indexes above maxidx, applied to the parameters where the conclusion does not have them.
  The order of the steps is that of Subgoal.retrofit*)
fun prove_subgoal {max_distance, maxidx} ctxt subgoal : thm Intro.result =
  let
    val {context = ctxt1, fix, thaw_thm, ...} = Concept_Type.fix_schematics ctxt [subgoal];
    val ((params, body), ctxt2) =
      Variable.focus_cterm NONE (Thm.cterm_of ctxt1 (fix subgoal)) ctxt1;
    val asms = Drule.strip_imp_prems body;
    val prems = map Thm.assume asms;
    val ctxt3 =
      Intro.destruct_assms {safe_intro = false, notation = false, masked_entries = false}
        Intro.Internal_Call prems ctxt2
      |> Concept_Search.with_premises prems;
  in
    (case
      Concept_Search.search
        {max_distance = max_distance, closing = bounded_simplifier ctxt3}
        ctxt3
        (Thm.term_of (Drule.strip_imp_concl body)) of
      Intro.Failed failure => Intro.Failed failure
    | Intro.Found {value = found, cut_short} =>
        let
          val idx = maxidx + 1;
          val ps = map #2 params;
          (*the variables that the rules leave start from index 0, as those of a rule that the
            user applies*)
          val th =
            prove ctxt3 found |> Raw_Simplifier.norm_hhf ctxt3 |> Drule.zero_var_indexes;
          val ((rule_inst, th'), ctxt4) = Subgoal.lift_import idx ps th ctxt3;
          val (conditions, th'') = Subgoal.lift_subgoals ctxt4 params asms th';
          val rule =
            th''
            |> Drule.implies_intr_list asms
            |> Drule.forall_intr_list ps
            |> Drule.implies_intr_list conditions
            |> fold_rev (Thm.forall_intr o #1) rule_inst
            |> fold (Thm.forall_elim o #2) rule_inst
            |> thaw_thm
            |> Thm.adjust_maxidx_thm idx
            |> singleton (Variable.export ctxt4 ctxt1);
        in Intro.Found {value = rule, cut_short = cut_short} end)
  end;



(** what the user is told about the limit on the goals of a call **)

fun searching n = "searching " ^ string_of_int n ^ (if n = 1 then " goal" else " goals");

fun increase n =
  "(increase it by \"declare [[concept_fact_goal_limit = " ^ string_of_int (2 * n) ^ "]]\")";

fun gave_up ctxt =
  let val n = Config.get ctxt Concept_Search.goal_limit
  in "gave up after " ^ searching n ^ " " ^ increase n end;

(*outputs: what the caller hands to the user*)
fun stopped_collecting ctxt outputs =
  let val n = Config.get ctxt Concept_Search.goal_limit in
    "stopped collecting alternative solutions after " ^ searching n ^ ", so " ^ outputs ^
    " may not be the weakest and may thus be unprovable " ^ increase n
  end;



(** the proof method **)

(*The subgoal i by concept_fact: the conditions that are left become subgoals, under its
  parameters and premises.  No schematic variable of the state is instantiated.  The state is
  put into HHF normal form first, as Subgoal.focus does*)
fun concept_fact_tac {max_distance, warn_goal_limit} ctxt i raw_st =
  let
    val st =
      raw_st |> Thm.solve_constraints |> Thm.transfer' ctxt
      |> Raw_Simplifier.norm_hhf_protect ctxt;
    fun warn text = if warn_goal_limit then warning ("Tactic concept_fact " ^ text) else ();
  in
    if i < 1 orelse i > Thm.nprems_of st then Seq.empty
    else
      let val subgoal = Thm.term_of (Thm.cprem_of st i) in
        (case
          prove_subgoal {max_distance = max_distance, maxidx = Thm.maxidx_of st} ctxt subgoal
         of
          Intro.Found {value = rule, cut_short} =>
            (if cut_short then
              warn (stopped_collecting ctxt "the proof obligations it outputs")
             else ();
             Thm.bicompose (SOME ctxt) {flatten = true, match = true, incremented = false}
               (false, rule, Thm.nprems_of rule - Logic.count_prems subgoal) i st)
        | Intro.Failed Intro.Stopped => (warn (gave_up ctxt); Seq.empty)
        | Intro.Failed _ => Seq.empty)
      end
  end;

val _ =
  Theory.setup
    (Method.setup \<^binding>\<open>concept_fact\<close>
      (Scan.lift (Scan.option (Args.$$$ "distance" |-- Args.colon |-- Parse.nat)) >>
        (fn max_distance => fn ctxt =>
          SIMPLE_METHOD'
            (concept_fact_tac {max_distance = max_distance, warn_goal_limit = true} ctxt)))
      "proof of a concept fact from the intro table");



(** the attribute concept_fact **)

(*a proposition is read and printed in the schematic mode, whatever the mode of the context: a
  schematic variable that the context binds, such as ?thesis, is its binding, any other is the
  proposition's own*)
val schematic = Proof_Context.set_mode Proof_Context.mode_schematic;

(*The proposition of a text: what a user writes, or what name_of prints at any of its levels.
  Where no reader reads it, the error is that of the system reader*)
fun read_prop ctxt text =
  (case Roundtrip_Syntax.read_prop (schematic ctxt) text of
    SOME prop => prop
  | NONE => Syntax.read_prop (schematic ctxt) text);

(*The text by which a proof refers to the theorem of a proposition: the attribute on the
  proposition, printed so that read_prop reads it back in this context.  A variable of the
  proposition that the context binds would be read as its binding, so such variables get
  indexes that neither the context binds nor the proposition has.  Where no text reads back,
  the text is the dummy fact, and the proof with it fails*)
fun name_of ctxt prop =
  let
    val binds = Variable.binds_of ctxt;
    val idx = Vartab.fold (Integer.max o #2 o #1) binds (Term.maxidx_of_term prop) + 1;
    fun apart (t as Var ((x, i), T)) =
          if Vartab.defined binds (x, i) then Var ((x, idx + i), T) else t
      | apart t = t;
  in
    (case Roundtrip_Syntax.string_of_prop (schematic ctxt) (Term.map_aterms apart prop) of
      SOME (_, text) => "[[concept_fact " ^ Symbol_Pos.quote_string_qq text ^ "]]"
    | NONE => "[[]]")
  end;

(*conditions ==> P for the proposition P of the text.  P is proved in its HHF normal form, as
  the proof method proves a subgoal, and comes back as it was written.  P may have premises:
  they are premises of the subgoal of every condition.  The schematic variables of P stay.  A
  condition that is left is in HHF normal form, under the parameters and premises of the normal
  form of P.  The theorem is proved in the context as it is, so it may have hypotheses*)
fun prove_proposition ctxt (text, pos) =
  let
    val prop = read_prop ctxt text;
    fun fail reason =
      error ("concept_fact could not prove " ^ quote (Syntax.string_of_term ctxt prop) ^
        Position.here pos ^ reason);
    (*P == its HHF normal form, which is what the proof method would get as a subgoal*)
    val hhf = Raw_Simplifier.rewrite_wrt ctxt true Drule.norm_hhf_eqs (Thm.cterm_of ctxt prop);
    val subgoal = Thm.term_of (Thm.rhs_of hhf);
  in
    (case
      prove_subgoal {max_distance = NONE, maxidx = Term.maxidx_of_term prop} ctxt subgoal
     of
      Intro.Found {value, cut_short} =>
        (if cut_short andalso Context_Position.is_visible ctxt then
          warning
            ("concept_fact " ^ stopped_collecting ctxt "the premises of the theorem it returns")
         else ();
         (*behind the conditions that are left, P as it was written*)
         Conv.fconv_rule
           (Conv.concl_conv (Thm.nprems_of value - Logic.count_prems subgoal)
             (K (Thm.symmetric hhf))) value)
    | Intro.Failed Intro.No_Plan => fail ""
    | Intro.Failed Intro.Stopped => fail (": it " ^ gave_up ctxt)
    | Intro.Failed Intro.Not_Concept_Goal =>
        fail
          (if null (Logic.strip_assums_hyp subgoal) then ": it is not a concept fact"
           else ": its conclusion is not a concept fact"))
  end;

val _ =
  Theory.setup
    (Attrib.setup \<^binding>\<open>concept_fact\<close>
      (Scan.lift (Parse.input Parse.embedded) >> (fn source =>
        Thm.rule_attribute [] (fn context => fn _ =>
          prove_proposition (Context.proof_of context)
            (Syntax.implode_input source, Input.pos_of source))))
      "the theorem of a proposition that concept_fact proves");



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
    val ctxt' =
      fold (fn cond =>
        Intro.destruct_assms {safe_intro = false, notation = false, masked_entries = false}
          Intro.Host_Premise [Thm.assume cond]) assumed ctxt
      |> Concept_Search.with_premises (map Thm.assume assumed);
  in
    unconditional_fact (bounded_simplifier ctxt') ctxt' host
    |> Option.map
        (Drule.implies_intr_list assumed #> singleton (Variable.export ctxt ctxt0) #>
          Drule.zero_var_indexes)
  end;

end;
