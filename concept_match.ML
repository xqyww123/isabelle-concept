(*  Title:      concept_match.ML

What a goal speaks of, and what the rules of concepts say there: the structures that the values in
a goal and the concept facts of a proof give; and for a rule the structure terms that its first
concept premise may be filled on, each with an estimate of the copy that of_concept makes there.
For a tool that chooses rules for a goal: it decides what it asks for and in which order it takes
what it gets; no copy is made here.
*)

signature CONCEPT_MATCH =
sig
  (*A structure, by its concept fact "concept term".  from_proof: that is a fact of the proof, else
    the goal alone shows the structure; parts: it and the concept facts that it gives along parent
    edges, the structure terms as the selector Simpset writes them, without those whose fields
    have no values and those that a structure before it has*)
  type goal_structure =
    {concept: string, term: term, from_proof: bool, parts: (string * term) list}
  val structures: Proof.context -> {goal: term list, facts: thm list} -> goal_structure list
  (*A rule with the first concept premise "concept ?S" where ?S is part, a structure term of the
    parts of goal_structure.  missing: the number of the different values that the rule reads there
    and the goal does not have, neither as they are nor as the rules of the selector Simpset
    rewrite them, UNIV left aside; fact: the theorem that the attribute
    concept_fact gives for "concept part".  estimate: none where that does not hold, or where the
    copy says nothing, each atom of its conclusion True or an equation with two equal sides, or
    nothing new; else prop, about what the copy states, whether an atom of its conclusion that says
    something, the left side of an equation and P of \<not> P, may unify with a subterm of the goal,
    and the size of prop.  The atoms of a conclusion: the conclusions that the simplifier of HOL
    takes out of it for rewrite rules (Simpdata.mk_atomize); True and False, which mk_atomize
    drops, are atoms*)
  type match =
    {goal_structure: goal_structure, concept: string, part: term, missing: int, fact: thm lazy,
     estimate: {prop: term, applies: bool, size: int} option lazy}
  val matches: Proof.context -> {goal: term list, structures: goal_structure list} ->
    thm -> match list
  (*whether the search proves the concept fact prop without a condition; its schematic variables
    are fixed*)
  val holds: Proof.context -> term -> bool
end;

structure Concept_Match: CONCEPT_MATCH =
struct

type goal_structure =
  {concept: string, term: term, from_proof: bool, parts: (string * term) list};

type match =
  {goal_structure: goal_structure, concept: string, part: term, missing: int, fact: thm lazy,
   estimate: {prop: term, applies: bool, size: int} option lazy};



(** terms **)

(*equal but for the names of schematic variables*)
val same_term = op aconv o apply2 Concept_Reasoner.canonical;
fun same_fact ((C, t), (D, u)) = C = D andalso same_term (t, u);

fun match_term thy env (v, t) = SOME (Pattern.match thy (v, t) env) handle Pattern.MATCH => NONE;

(*the subterms of a goal, as Concept_Type.fold_goal_subterms gives them*)
fun goal_subterms ctxt goal =
  Termset.build
    (Concept_Type.fold_goal_subterms ctxt (K true) Termset.insert
      (map Envir.beta_eta_contract goal));

(*the same constant or free variable at the head, and as many arguments: Term.could_unify does not
  count the arguments*)
fun same_shape (t, u) =
  let
    val (h, ts) = Term.strip_comb t and (h', us) = Term.strip_comb u;
    val same_head =
      (case (h, h') of
        (Const (a, _), Const (b, _)) => a = b
      | (Free (a, _), Free (b, _)) => a = b
      | _ => false);
  in same_head andalso length ts = length us end;

(*the abstractions at the head of t taken off, with new schematic variables for what they bind*)
fun without_abstractions t =
  let
    fun strip i (Abs (_, T, b)) = strip (i + 1) (subst_bound (Var (("x", i), T), b))
      | strip _ b = b;
  in strip (Term.maxidx_of_term t + 1) t end;

(*whether some subterm is an instance of the value v*)
fun occurs_in thy subterms v =
  Termset.member subterms v orelse
  Term.is_schematic v andalso
    subterms |> Termset.exists (fn s =>
      (is_Var (Term.head_of v) orelse same_shape (v, s)) andalso Pattern.matches thy (v, s));



(** structure terms and concept facts **)

(*whether the fields of a structure term have values at all; where they have none, the rules of its
  concept apply as they are*)
fun readable thy u =
  not (Concept_Type.skeleton_is_variable thy (Concept_Type.below_major_views thy u));

fun fact_prop (C, u) = HOLogic.mk_Trueprop (Concept_Type.holds C u);

(*whether the search proves the concept fact without a condition*)
fun holds ctxt prop =
  let val {context, fix, ...} = Concept_Type.fix_schematics ctxt [prop] in
    is_some
      (Concept_Fact.unconditional_fact (Concept_Fact.bounded_simplifier context) context (fix prop))
  end;



(** the structures of a goal **)

(*how many structures a goal gives at most, and of how many the concept fact is tried to find them:
  a search that fails costs far more than one that succeeds*)
val max_structures = 8;
val max_tried = 3 * max_structures;

(*Three things give a structure.  A concept fact of the proof, where its structure term shares a
  variable or a constant with the goal.  A value of the table of values that is a subterm of the
  goal, where the match with it fixes all parameters and type variables of the structure: an
  instance whose parameters are spread over several values is not found, nor one with a field of a
  parameter in its value, as lift (mult G), where the goal has the value of that field, lift (+).
  An instance that is written in the goal; one that is written only in another fact of the proof
  is not found.

  The order: those of the proof first; then by the rarest value, the number of structures found
  that have the value being the smallest, so that a value of k structures gets at most k places;
  then by the number of their values in the goal, and by the number of their parts, the larger
  first.  An instance written in the goal counts as a value that it alone has.  A part is listed
  once, at the first structure with it; a structure that would list none is left out, and one
  whose concept fact the search does not prove.  After max_tried searches no more are made*)
fun structures ctxt {goal, facts} =
  let
    val thy = Proof_Context.theory_of ctxt;
    val subterms = goal_subterms ctxt goal;
    val has = Termset.member subterms;
    val by_constant =
      Symtab.build (subterms |> Termset.fold_rev (fn s =>
        (case Term.head_of s of Const (c, _) => Symtab.cons_list (c, s) | _ => I)));

    (* of the proof *)

    val speaks_of_goal =
      Term.exists_subterm (fn a => (is_Free a orelse is_Const a) andalso has a);
    val of_proof =
      facts |> map_filter (fn th =>
        (case Concept_Package.dest_fact thy (Thm.concl_of th) of
          SOME (C, _, t) =>
            if speaks_of_goal t then SOME (C, Envir.beta_eta_contract t) else NONE
        | NONE => NONE));

    (* of the goal *)

    fun instance_at t =
      (case Term.head_of t of Const (c, _) => Concept_Type.get_instance thy c | _ => NONE);
    (*(s, (C, t, env)): the subterm s is a value of the structure term t, as env instantiates it, of
      the concept C; by the constant of the instance t, "" where t is a variable.  Not of the body
      of an abstraction: one like ?x * 2 would match every product*)
    val values =
      Symtab.dest by_constant |> maps (fn (c, ss) =>
        Concept_Type.values_headed_by thy c
        (*the values that the user's simp reads; a field that a concept shares with another of
          its parts is no value of it*)
        |> filter (fn {bound, const, from_instance, unfolds, ...} =>
            null bound andalso unfolds andalso (from_instance orelse dest_Const_name const <> c))
        |> maps (fn {value, part, declared, ...} =>
          let
            val t = List.last (Concept_Package.below_views thy part);
            val (name, C) =
              (case instance_at t of
                SOME {concept, ...} => (declared, #2 concept)
              | NONE => ("", declared));
            fun hit s =
              if same_shape (value, s) then
                match_term thy (Vartab.empty, Vartab.empty) (value, s)
                |> Option.map (fn env => (name, (s, (C, t, env))))
              else NONE;
          in map_filter hit ss end));
    fun fixes (tyenv, tenv) t =
      forall (Vartab.defined tyenv o #1) (Term.add_tvars t []) andalso
      forall (Vartab.defined tenv o #1) (Term.add_vars t []);
    val of_values =
      values |> map_filter (fn (_, (_, (C, t, env))) =>
        if fixes env t then SOME (C, Envir.beta_eta_contract (Envir.subst_term env t)) else NONE);
    val written =
      Symtab.dest by_constant |> maps (fn (c, ss) =>
        (case Concept_Type.get_instance thy c of
          SOME {concept = (_, C), params, ...} =>
            filter (fn s => length (#2 (Term.strip_comb s)) = length params) ss |> map (pair C)
        | NONE => []));

    (* the order *)

    val values_by_name = Symtab.make_list values;
    (*the values of a structure term that the goal has, also those that do not fix it*)
    fun values_of t =
      (if has t andalso is_some (instance_at t) then [t] else []) @
      (distinct (op =) ["", (case Term.head_of t of Const (c, _) => c | _ => "")]
        |> maps (Symtab.lookup_list values_by_name)
        |> map_filter (fn (s, (_, t', env)) =>
            if is_some (match_term thy env (t', t)) then SOME s else NONE))
      |> distinct same_term |> map Concept_Reasoner.canonical;
    fun parts_of fact =
      Concept_Package.along_parent_edges (K true) thy fact
      |> map_filter (fn (C, u, _) => if readable thy u then SOME (C, u) else NONE);
    val found =
      map (pair true) of_proof @ map (pair false) (of_values @ written)
      |> distinct (same_fact o apply2 #2)
      |> map (fn (from_proof, fact) =>
          {from_proof = from_proof, fact = fact, values = values_of (#2 fact),
           parts = Lazy.lazy (fn () => parts_of fact)});
    val structures_with =
      Termtab.build (found |> fold (fn {values, ...} =>
        fold (fn v => Termtab.map_default (v, 0) (Integer.add 1)) values));
    fun rarity {from_proof = _, fact = _, values, parts = _} =
      fold (Integer.min o the o Termtab.lookup structures_with) values (length found);
    val ordered =
      map (`rarity) found |> sort
       (bool_ord o swap o apply2 (#from_proof o #2) |||
        int_ord o apply2 #1 |||
        rev_order o int_ord o apply2 (length o #values o #2) |||
        rev_order o int_ord o apply2 (length o Lazy.force o #parts o #2));

    (* the first of them *)

    (*n: the places left; k: the searches left*)
    fun take_first _ _ _ [] = []
      | take_first 0 _ _ _ = []
      | take_first _ 0 _ _ = []
      | take_first n k held ((_, {from_proof, fact = fact as (C, t), parts, ...}) :: rest) =
          let
            val own =
              Lazy.force parts |> map (apsnd (Concept_Type.selector_form ctxt))
              |> filter (readable thy o #2)
              |> distinct same_fact |> filter_out (member same_fact held);
          in
            if null own then take_first n k held rest
            else if holds ctxt (fact_prop fact) then
              {concept = C, term = t, from_proof = from_proof, parts = own} ::
                take_first (n - 1) (k - 1) (own @ held) rest
            else take_first n (k - 1) held rest
          end;
  in take_first max_structures max_tried [] ordered end;



(** a rule at the structures **)

(*the subterms of t that are a constant, a field or another but no view, applied to the variable S
  under views*)
fun reads_on thy S t =
  let
    fun is_view c = is_some (Concept_Type.view_concept thy c);
    fun on_S (Const (c, _) $ w) = is_view c andalso on_S w
      | on_S w = w aconv S;
    fun walk (u as Const (c, _) $ w) =
          if not (is_view c) andalso on_S w then insert (op aconv) u else walk w
      | walk (f $ a) = walk f #> walk a
      | walk (Abs (_, _, b)) = walk b
      | walk _ = I;
  in walk t [] end;

(*The atoms of the conclusion of prop: the conclusions that the simplifier of HOL takes out of it
  for rewrite rules, as Simpdata.mk_atomize does.  A conclusion headed by a connective of
  Simpdata.mksimps_pairs, those of HOL with Ball, which Set adds (Main's simpset uses them), gives
  the conclusions of the destruct rules of the connective, matched to it instead of resolved,
  their variables apart from its own.  True and False, which mk_atomize drops, are atoms: a
  conclusion False keeps its estimate*)
fun atoms thy prop =
  let
    fun destruct c rl =
      let
        val rule = Logic.incr_indexes ([], Term.maxidx_of_term c + 1) (Thm.prop_of rl);
        val env = Pattern.match thy (#1 (Logic.dest_implies rule), c) (Vartab.empty, Vartab.empty);
      in Envir.beta_norm (Envir.subst_term env (Logic.strip_imp_concl rule)) end;
    fun rules_at (\<^Const_>\<open>Trueprop for t\<close>) =
          (case Term.head_of t of
            Const (a, _) => these (AList.lookup (op =) Simpdata.mksimps_pairs a)
          | _ => [])
      | rules_at _ = [];
    fun open_at c =
      (case rules_at c of
        [] => [c]
      | rls => (maps open_at (map (destruct c) rls) handle Pattern.MATCH => [c]));
  in open_at (Logic.strip_imp_concl prop) end;

(*whether an atom is True or an equation with two equal sides*)
fun says_nothing atom =
  (case atom of
    \<^Const_>\<open>Trueprop for \<^Const_>\<open>True\<close>\<close> => true
  | \<^Const_>\<open>Trueprop for \<^Const_>\<open>HOL.eq _ for t u\<close>\<close> => t aconv u
  | \<^Const_>\<open>Pure.eq _ for t u\<close> => t aconv u
  | _ => false);

(*the left side of an atom that is an equation, and P of an atom \<not> P, which the simplifier of
  HOL takes as P = False, unless that has a variable at its head; else the atom*)
fun conclusion_pattern atom =
  (case atom of
    \<^Const_>\<open>Trueprop for t\<close> =>
      let
        val u =
          (case t of
            \<^Const_>\<open>HOL.eq _ for l _\<close> => l
          | \<^Const_>\<open>Not for P\<close> => P
          | _ => t);
      in if is_Var (Term.head_of u) then t else u end
  | t => t);

(*To be applied to the goal and its structures once, and what it gives to every rule: what a rule
  does not change is computed once.  Only a rule whose first concept premise is on a variable of
  the type of a structure term matches there.  A value that begins with a pattern stays applied
  to its arguments in an estimate, where the copy has the body of the pattern*)
fun matches _ {structures = [], ...} = K []
  | matches ctxt {goal, structures} =
      let
        val thy = Proof_Context.theory_of ctxt;
        val subterms = goal_subterms ctxt goal;
        val held = maps #parts structures;
        (*each structure term once, with the first structure that has it; apart: gives the variables
          of a rule indexes that those of the structure term do not have*)
        val targets =
          structures |> maps (fn s => map (pair s o #2) (#parts s))
          |> distinct (same_term o apply2 #2)
          |> map (fn (s, u) =>
              {goal_structure = s, part = u, typ = fastype_of u,
               apart = Logic.incr_indexes ([], Term.maxidx_of_term u + 1)});

        val holds_at = Termtab.term_cache (holds ctxt);
        val fact_at =
          Termtab.term_cache (fn prop => Concept_Fact.prove_prop ctxt (prop, Position.none));

        (* on a structure term *)

        val form = Termtab.term_cache (Concept_Type.selector_form ctxt);
        val field = Termtab.term_cache (Envir.beta_eta_contract o Concept_Type.read_values ctxt);

        (* a statement as the selector Simpset rewrites it, on terms *)

        (*one step at the head of a term: a field or a view on a structure term, or a rule.  Not
          followed are permutative rules, rules with other premises than concept _, procedures
          and congruence rules*)
        fun changed f t = let val t' = f t in if t' aconv t then NONE else SOME t' end;
        fun at_structure (t as Const (c, _) $ _) =
              if Concept_Type.is_field thy c then changed field t
              else if is_some (Concept_Type.view_concept thy c) then changed form t
              else NONE
          | at_structure _ = NONE;
        val rewrite = Concept_Type.rewrite_by_rule ctxt;
        fun by_rule ctxt' t =
          (case rewrite t of NONE => NONE | t' => (Simp_Steps.step ctxt'; t'));
        (*without the rules where they take more steps than the selector Simpset may*)
        fun rewritten t =
          if Concept_Type.may_rewrite ctxt t then
            (case
              Simp_Steps.limited (Config.get ctxt Concept_Type.selector_simp_step_limit)
                (fn ctxt' => Pattern.rewrite_term thy [] [at_structure, by_rule ctxt'] t) ctxt of
              SOME t' => t'
            | NONE => Pattern.rewrite_term thy [] [at_structure] t)
          else t;

        (* what a rule reads *)

        fun absent v = not (Concept_Type.is_UNIV v) andalso not (occurs_in thy subterms v);
        (*For a constant applied to a structure term: written, the same on the form of the
          structure term, for a field its value; missing, the value of the field, or the right side
          of an equation of rewrites for the constant, where the goal does not have it; none for
          UNIV.  The goal may have the value as the estimate writes it.  In an equation c part x = r
          the x stand for any terms of the goal*)
        val read_at =
          Termtab.term_cache (fn t =>
            let
              val (c, w) = Term.dest_comb t;
              val t' = c $ form w;
              val is_field = Concept_Type.is_field thy (dest_Const_name c);
              val written = if is_field then field t' else t';
              val value =
                if is_field then SOME written
                else Option.map without_abstractions (Concept_Type.value_by_rewrites ctxt t');
            in
              {written = written,
               missing =
                value |> Option.mapPartial
                  (Option.filter (fn v => absent v andalso absent (rewritten v)))}
            end);

        (* a rule at a target *)

        (*whether the pattern of one of the atoms may unify with a subterm of the goal*)
        fun applies concls =
          concls |> exists (fn atom =>
            let val p = conclusion_pattern atom in
              subterms |> Termset.exists (fn s => same_shape (p, s) andalso Term.could_unify (p, s))
            end);

        (*the targets of the type of S, a variable of a rule; types: puts their types into a term of
          the rule*)
        fun fitting S {goal_structure, part, typ, apart} =
          SOME
            {goal_structure = goal_structure, part = part,
             types =
              Envir.subst_term_types (Sign.typ_match thy (fastype_of (apart S), typ) Vartab.empty)
                o apart}
          handle Type.TYPE_MATCH => NONE;
        (*rule: its proposition; C ?S: its first concept premise.  reads: what reads_on gives for
          the rule without that premise, as functions of ?S; statement: the rule without it, as a
          function of ?S and of the reads*)
        fun at_target rule C reads statement {goal_structure, part, types} =
          let
            val read = map (fn t => read_at (Term.betapply (types t, part))) reads;
            val fact = fact_prop (C, part);
            fun estimate () =
              if not (member same_fact held (C, part) orelse holds_at fact) then NONE
              else
                let
                  val prop =
                    Term.betapplys (types statement, part :: map #written read)
                    |> Envir.beta_norm |> rewritten |> Concept_Type.meta_true_term thy
                    |> Envir.beta_eta_contract;
                  val concls = filter_out says_nothing (atoms thy prop);
                in
                  (*fact holds; another concept fact is asked only where the copy says what the
                    rule says on another structure term*)
                  if null concls orelse
                    not (Concept_Import.is_changed thy
                      {general = rule, copy = prop,
                       holds = fn prop' => prop' aconv fact orelse holds_at prop'})
                  then NONE
                  else SOME {prop = prop, applies = applies concls, size = Term.size_of_term prop}
                end;
          in
            {goal_structure = goal_structure, concept = C, part = part,
             missing = length (distinct (op aconv) (map_filter #missing read)),
             fact = Lazy.lazy (fn () => fact_at fact), estimate = Lazy.lazy estimate}
          end;
      in
        fn rule =>
          let val i = Concept_Import.concept_premise thy rule in
            (case if i = 0 then NONE else Concept_Package.dest_fact thy (Thm.prem_of rule i) of
              SOME (C, _, S as Var _) =>
                (case map_filter (fitting S) targets of
                  [] => []
                | fits =>
                    let
                      val prop = Envir.beta_eta_contract (Thm.prop_of rule);
                      val (prems, concl) = Logic.strip_horn prop;
                      val rest = Logic.list_implies (nth_drop (i - 1) prems, concl);
                      val reads = reads_on thy S rest;
                      val statement = fold_rev lambda (S :: reads) rest;
                    in map (at_target prop C (map (lambda S) reads) statement) fits end)
            | _ => [])
          end
      end;

end;
