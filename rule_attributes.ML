(*  Title:      rule_attributes.ML

Attributes on rules.  xOF: the facts given fill the premises of a rule by position, _ skipping a
position.  A fact that as a whole is the premise, its hypotheses included, closes it, and nothing
is left in its place; any other fills it as OF does.  An iff or a definition of a proposition is
read as its rule: the conjuncts of its right side, each read as a rule, are the premises.  Where
more facts are given than the rule has premises, its conclusion is read as a rule first, and the
result is atomized back.

A concept fact at a concept premise, and the number of premises of an iff, go through Pure's
Concept (is_concept_prop, fill_premise, copy_rule, iff_premise_count), where session Concept
registers its hooks.  The parameters are what the two callers differ in: the attribute xOF of
session Concept, and Minilang, which takes xOF from the record Concept.minilang (INDEX 5.4,
5.5).
*)

signature RULE_ATTRIBUTES =
sig
  type unfilled =
   {rule: thm, read: thm, facts: (thm * Position.T) option list, i: int, fact: thm,
    pos: Position.T, current: thm, at: int}
  type params =
   {prove_premise: Proof.context -> thm -> term -> thm option,
    too_many: Proof.context -> {rule: thm, premises: int, facts: int} -> string,
    unfilled: Proof.context -> unfilled -> string}
  val atomize_conv: Proof.context -> conv
  val is_iff: term -> bool
  val iff_rule: Proof.context -> int option -> thm -> thm
  val keep_cases: Proof.context -> thm -> (int * int) list -> thm -> thm
  val xOF: params -> Proof.context -> (thm * Position.T) option list -> thm -> thm
end;

structure Rule_Attributes: RULE_ATTRIBUTES =
struct

(** parameters **)

(*A fact that does not fill its premise.  rule: as given; read: as its positions are read; i: the
  position; current: the rule being filled, in which the premise is number at*)
type unfilled =
 {rule: thm, read: thm, facts: (thm * Position.T) option list, i: int, fact: thm,
  pos: Position.T, current: thm, at: int};

(*prove_premise: a premise proved from the fact that does not fill it; too_many, unfilled: the
  texts of the errors*)
type params =
 {prove_premise: Proof.context -> thm -> term -> thm option,
  too_many: Proof.context -> {rule: thm, premises: int, facts: int} -> string,
  unfilled: Proof.context -> unfilled -> string};



(** atomizing **)

(*Object_Logic.atomize, the names of bound variables kept: it contracts them away, while
  Object_Logic.atomize_term keeps them, so its result is converted to that of the latter.  A
  result that is no judgment of the object logic is refused*)
fun atomize_conv ctxt ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>Trueprop for _\<close> => Conv.all_conv ct
  | t =>
      let
        val eq = Object_Logic.atomize ctxt ct;
        val target =
          let val u = Object_Logic.atomize_term ctxt t
          in if fastype_of u = \<^Type>\<open>bool\<close> then HOLogic.mk_Trueprop u else u end;
        val damaged = Thm.term_of (Thm.rhs_of eq);
        val eq' =
          if damaged aconv target orelse
            not (Envir.beta_eta_contract damaged aconv Envir.beta_eta_contract target)
          then eq
          else
            Thm.transitive eq
              (Thm.transitive (Drule.beta_eta_conversion (Thm.rhs_of eq))
                (Thm.symmetric (Drule.beta_eta_conversion (Thm.cterm_of ctxt target))));
      in
        (case Thm.prop_of eq' of
          _ $ _ $ \<^Const_>\<open>Trueprop for _\<close> => eq'
        | _ => raise CTERM ("Fail to atomize", [ct]))
      end);


(* the conclusion read as a rule *)

val all_rule = @{thm atomize_all[symmetric]};
val imp_rule = @{thm atomize_imp[symmetric]};
val ball_rule = @{thm atomize_ball[symmetric]};

(*the outer quantifiers, bounded ones included, and implications of the object logic as those of
  Pure, by the rules of HOL's [rulify] set, until there are n premises*)
fun rulify_conv n ctxt ct =
  if n <= Logic.count_prems (Thm.term_of ct) then Conv.all_conv ct
  else
    (case Thm.term_of ct of
      Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs _ =>
        Conv.arg_conv (Conv.abs_conv (rulify_conv n o #2) ctxt) ct
    | Const (\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ _ => Conv.arg_conv (rulify_conv (n - 1) ctxt) ct
    | \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>All _ for _\<close>\<close>\<close> =>
        (Conv.rewr_conv all_rule then_conv rulify_conv n ctxt) ct
    | \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>implies for _ _\<close>\<close>\<close> =>
        (Conv.rewr_conv imp_rule then_conv rulify_conv n ctxt) ct
    | \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>Ball _ for _ _\<close>\<close>\<close> =>
        (Conv.rewr_conv ball_rule then_conv rulify_conv n ctxt) ct
    | _ => raise CTERM ("rulify_conv", [ct]));

(*the body of a quantifier of the object logic, which need not be written as an abstraction*)
fun binder_body (Abs (_, _, t)) = t
  | binder_body t = Term.incr_boundvars 1 t $ Bound 0;

(*the premises that reading the conclusion as a rule can give: implications of Pure and of the
  object logic, and bounded quantifiers, under quantifiers*)
fun count_prems (Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs (_, _, t)) = count_prems t
  | count_prems (Const (\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ t) = 1 + count_prems t
  | count_prems \<^Const_>\<open>Trueprop for t\<close> = count_object_prems t
  | count_prems _ = 0
and count_object_prems \<^Const_>\<open>All _ for t\<close> = count_object_prems (binder_body t)
  | count_object_prems \<^Const_>\<open>implies for _ t\<close> = 1 + count_object_prems t
  | count_object_prems \<^Const_>\<open>Ball _ for _ t\<close> = 1 + count_object_prems (binder_body t)
  | count_object_prems _ = 0;



(** iff **)

(*an iff, or a definition of a proposition*)
fun is_iff \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>HOL.eq T for _ _\<close>\<close>\<close> = T = \<^Type>\<open>bool\<close>
  | is_iff \<^Const_>\<open>Pure.eq T for _ _\<close> = T = \<^Type>\<open>bool\<close>
  | is_iff _ = false;

(*A ⟷ B1 ∧ … ∧ Bn as B1 ⟹ … ⟹ Bn ⟹ A, each Bi read as a rule, A as it is; the same for
  A ≡ … .  count: n, the conjunct Bn not split further; none: every conjunct on the right
  spine*)
fun iff_rule ctxt count th =
  let
    val eq =
      (case Thm.prop_of th of
        Const (\<^const_name>\<open>Pure.eq\<close>, _) $ _ $ _ => th RS @{thm meta_eq_to_obj_eq}
      | _ => th);
    fun split i rule =
      if is_some count andalso i >= the count then rule
      else
        (case Thm.prem_of rule i of
          \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>conj for _ _\<close>\<close>\<close> =>
            split (i + 1) (@{thm conjI} RSN (i, rule))
        | _ => rule);
  in
    split 1 (eq RS @{thm iffD2})
    |> Seq.hd o ALLGOALS (Object_Logic.rulify_tac ctxt)
    |> Drule.zero_var_indexes
  end;



(** case tags **)

(*where premise p of a rule is after premise j is filled with m premises more in its place, for
  each (j, m) of fills, from right to left as OF fills them*)
fun moved fills p = p + fold (fn (j, m) => fn s => if j < p then s + m else s) fills 0;

(*The case tags of rule (Rule_Cases) on filled, which is rule, without tags, with premise j filled
  and m premises more in its place, for each (j, m) of fills.  A consumed premise filled lowers
  the count by one and the premises in its place are consumed; a premise after the consumed ones
  filled loses its case, and the premises in its place take the name "", which makes no case
  (Proof_Context.update_cases).  The count is stored where rule stores it, or where filled read
  without it would consume other premises*)
fun keep_cases ctxt rule fills filled =
  let
    val tags = Thm.get_tags rule;
    val counted = AList.defined (op =) tags "consumes";
    val named = AList.defined (op =) tags "case_names";
    val kept = Rule_Cases.save rule filled;
  in
    if not counted andalso not named then kept
    else
      let
        val {consumes = k, positions, cases, ...} = Rule_Cases.concept_get ctxt rule;
        val {consumes = read_as, positions = positions', ...} = Rule_Cases.concept_get ctxt filled;
        val k' = moved fills (k + 1) - 1;
        (*the own premises after the consumed ones, those of the cases (Rule_Cases.concept_get)*)
        fun case_prems k ps th =
          filter (fn p => p > k andalso not (member (op =) ps p)) (1 upto Thm.nprems_of th);
        val old = case_prems k positions rule;
        val at =
          map_filter (fn (p, c) =>
              if AList.defined (op =) fills p then NONE else SOME (moved fills p, c))
            (take (length cases) old ~~ take (length old) cases) @
          maps (fn (j, m) =>
              if j > k then map (rpair (("", []), [])) (moved fills j upto moved fills j + m)
              else [])
            fills;
        val cases' =
          case_prems k' positions' filled
          |> map (AList.lookup (op =) at) |> take_prefix is_some |> map the
          |> drop_suffix (fn ((a, _), _) => a = "");
        fun put_names th =
          the (#2 (Rule_Cases.cases_hyp_names (map (#1 o #1) cases') (map (#2 o #1) cases')
            (Context.Proof ctxt, th)));
      in
        kept
        |> (counted orelse k' <> read_as) ? Rule_Cases.put_consumes (SOME k')
        |> named ? put_names
      end
  end;



(** xOF **)

local

(*the numbered positions where a fact is given*)
fun given_positions args =
  map_index (fn (j, arg) => Option.map (pair (j + 1)) arg) args |> map_filter I;

(*Premise i of the rule closed by a fact that as a whole is that premise, its hypotheses
  included, as the method fact closes a goal.  None where it is not, or where a function variable
  would have to be guessed or a flex-flex pair left: there are several ways then*)
fun close_prem ctxt fact i rule =
  let val ctxt' = ctxt |> Context_Position.set_visible false |> Config.put Unify.search_bound 0 in
    (case Seq.pull (Proof_Context.fact_tac ctxt' [fact] i rule) of
      SOME (closed, _) =>
        if length (Thm.tpairs_of closed) > length (Thm.tpairs_of rule) then NONE
        else SOME (Thm.solve_constraints closed)
    | NONE => NONE)
  end;

(*a fact with its m premises as one, and the rule that gives this one from the m: it closes a
  premise filled by the former exactly where the fact is that premise as a whole*)
fun as_one m fact =
  Drule.comp_no_flatten (Drule.protectD, 1) 1 (Conjunction.uncurry_balanced m fact);
fun one_from m = Conjunction.curry_balanced m Drule.protectI;

in

fun xOF ({prove_premise, too_many, unfilled}: params) ctxt args rule =
  let
    val thy = Proof_Context.theory_of ctxt;
    val rule = Thm.transfer thy rule;
    val args = map (Option.map (apfst (Thm.transfer thy))) args;
    val n = length args;

    (* the positions *)

    val as_rule =
      if is_iff (Thm.prop_of rule) then iff_rule ctxt (Concept.iff_premise_count ctxt rule) rule
      else rule;
    val premises = count_prems (Thm.prop_of as_rule);
    val _ =
      if n > premises then error (too_many ctxt {rule = rule, premises = premises, facts = n})
      else ();
    val conclusion_read = n > Thm.nprems_of as_rule;
    val read =
      if conclusion_read then
        Conv.fconv_rule (rulify_conv n ctxt) as_rule
        |> Raw_Simplifier.norm_hhf ctxt
        |> Thm.forall_elim_vars (Thm.maxidx_of as_rule + 1)
      else as_rule;

    (*k: the leftmost position where a concept fact meets a concept premise; others: the other
      positions where one does; plain: the rest*)
    val given = given_positions args;
    val conceptual =
      filter (fn (j, (fact, _)) =>
        Concept.is_concept_prop ctxt (Thm.prem_of read j) andalso
          Concept.is_concept_prop ctxt (Thm.prop_of fact)) given;
    val (k, others) =
      (case conceptual of [] => (NONE, []) | first :: rest => (SOME first, rest));
    val plain = filter_out (AList.defined (op =) conceptual o #1) given;

    (* filling one position *)

    (*the fact at position i fills premise number at of the rule: as it is, read as a rule, or
      by the premise that prove_premise proves from it; the case tags kept*)
    fun discharge (i, (fact, pos)) at current =
      let
        fun fail () =
          error (unfilled ctxt
            {rule = rule, read = read, facts = args, i = i, fact = fact, pos = pos,
             current = current, at = at});
        val th =
          fact RSN (at, current)
          handle THM _ =>
            (Object_Logic.rulify ctxt fact RSN (at, current)
              handle THM _ =>
                (case prove_premise ctxt fact (Thm.prem_of current at) of
                  SOME proved => (proved RSN (at, current) handle THM _ => fail ())
                | NONE => fail ()));
      in keep_cases ctxt current [(at, Thm.nprems_of th - Thm.nprems_of current)] th end;

    (*The facts that may be their premises as a whole, in rule form, with the number of their
      premises: that of the hypotheses of the premise, at least one*)
    val candidates =
      given |> map_filter (fn (j, (fact, _)) =>
        (case length (Logic.strip_assums_hyp (Thm.prem_of read j)) of
          0 => NONE
        | m =>
            let val fact' = Raw_Simplifier.norm_hhf ctxt fact
            in if Thm.nprems_of fact' = m then SOME (j, (m, fact')) else NONE end));

    (*the rule filled; whole: the candidates that are to close their premises*)
    fun fill whole =
      let
        fun close fact at current =
          close_prem ctxt fact at current |> Option.map (keep_cases ctxt current [(at, ~1)]);

        (*the rule with position j filled too, and for each position the premises more in its
          place*)
        fun add j filled (current, added) =
          (filled, AList.update (op =) (j, Thm.nprems_of filled - Thm.nprems_of current) added);

        (* the plain positions: all at once by OF, else from right to left, so that each fact
           meets its premise as read *)

        (*a fact of whole at first as one premise, which is judged when all the facts have
          instantiated the rule*)
        fun first (j, (fact, _)) =
          (case AList.lookup (op =) whole j of
            SOME (m, fact') => as_one m fact'
          | NONE => fact);
        val filled_at_first =
          if null plain then (read, [])
          else
            let val added = map (fn arg as (j, _) => (j, Thm.nprems_of (first arg) - 1)) plain in
              ((read OF
                  map (fn j =>
                    (case AList.lookup (op =) plain j of
                      SOME arg => first (j, arg)
                    | NONE => Drule.asm_rl))
                    (1 upto fold (Integer.max o #1) plain 0))
                |> keep_cases ctxt read added,
               added)
            end
            handle THM _ =>
              fold_rev (fn arg as (j, _) => fn state as (current, _) =>
                  if AList.defined (op =) whole j then
                    (add j (keep_cases ctxt current [(j, 0)] (first arg RSN (j, current))) state
                      handle THM _ => state)
                  else add j (discharge arg j current) state)
                plain (read, []);

        (*left: the facts of whole that do not close their premises*)
        val ((filled, added), left) =
          fold_rev (fn (j, (m, fact')) => fn (state as (current, added), left) =>
              (case close (if AList.defined (op =) added j then one_from m else fact')
                  (moved added j) current of
                SOME closed => (add j closed state, left)
              | NONE => (state, j :: left)))
            (filter_out (AList.defined (op =) conceptual o #1) whole) (filled_at_first, []);
        (*where premise j of read now is: positions are filled from right to left, so only those
          left of it move it*)
        val now = moved added;

        (* the concept positions: k last, by the copy of the rule at its fact *)

        fun by hook (arg as (j, (fact, pos))) =
          hook {context = ctxt, rule = rule, fact = fact, i = now j, pos = pos}
            (fn ({i, ...}: Concept.fill) => fn current =>
              (case Option.mapPartial (fn (_, fact') => close fact' i current)
                  (AList.lookup (op =) whole j) of
                SOME closed => closed
              | NONE => discharge arg i current));
      in
        if null left then
          fold_rev (by Concept.fill_premise) others filled
          |> (case k of NONE => I | SOME arg => by Concept.copy_rule arg)
        else fill (filter_out (member (op =) left o #1) whole)
      end;

    (*a premise closed can leave a concept fact without a way to fill its own: then none is
      closed*)
    val result =
      if null candidates then fill [] else (fill candidates handle ERROR _ => fill []);
  in
    if conclusion_read then Conv.fconv_rule (atomize_conv ctxt) result else result
  end;

end;

end;
