(*  Title:      rule_attributes.ML

Attributes on rules.  xOF: the facts given fill the premises of a rule by position, as OF fills
them, _ skipping a position.  An iff or a definition of a proposition is read as its rule: the
conjuncts of its right side, each read as a rule, are the premises.  Where more facts are given
than the rule has premises, its conclusion is read as a rule first, and the result is atomized
back.

Shared byte for byte by session Concept and Minilang (section 9 of the index of the concept
plans), so it refers to neither: what the two differ in comes as parameters, among them the hooks
of the concept patch of Pure.
*)

signature RULE_ATTRIBUTES =
sig
  type fill = {context: Proof.context, fact: thm, i: int, pos: Position.T}
  type concept =
   {is_concept_prop: Proof.context -> term -> bool,
    fill_premise: fill -> (fill -> thm -> thm) -> thm -> thm,
    copy_rule: fill -> (fill -> thm -> thm) -> thm -> thm,
    iff_premise_count: Proof.context -> thm -> int option}
  type unfilled =
   {rule: thm, read: thm, facts: (thm * Position.T) option list, i: int, fact: thm,
    pos: Position.T, current: thm, at: int}
  type params =
   {concept: concept option,
    prove_premise: Proof.context -> thm -> term -> thm option,
    too_many: Proof.context -> {rule: thm, premises: int, facts: int} -> string,
    unfilled: Proof.context -> unfilled -> string}
  val atomize_conv: Proof.context -> conv
  val is_iff: term -> bool
  val iff_rule: Proof.context -> int option -> thm -> thm
  val xOF: params -> Proof.context -> (thm * Position.T) option list -> thm -> thm
end;

structure Rule_Attributes: RULE_ATTRIBUTES =
struct

(** parameters **)

(*premise i of a rule, to be filled by a fact written at pos; the rule is the state of the
  hooks*)
type fill = {context: Proof.context, fact: thm, i: int, pos: Position.T};

(*The hooks of the concept patch of Pure, given as its Concept.is_concept_prop,
  Concept.fill_premise, Concept.copy_rule and Concept.iff_premise_count.  fill_premise: a concept
  premise filled by a concept fact, else by the fallback; copy_rule: the same, the result being
  the copy of the rule at the fact; iff_premise_count: the number of premises of the rule that an
  iff or a definition is read as, none for one per conjunct on the right spine*)
type concept =
 {is_concept_prop: Proof.context -> term -> bool,
  fill_premise: fill -> (fill -> thm -> thm) -> thm -> thm,
  copy_rule: fill -> (fill -> thm -> thm) -> thm -> thm,
  iff_premise_count: Proof.context -> thm -> int option};

(*A fact that does not fill its premise.  rule: as given; read: as its positions are read; i: the
  position; current: the rule being filled, in which the premise is number at*)
type unfilled =
 {rule: thm, read: thm, facts: (thm * Position.T) option list, i: int, fact: thm,
  pos: Position.T, current: thm, at: int};

(*prove_premise: a premise proved from the fact that does not fill it; too_many, unfilled: the
  texts of the errors*)
type params =
 {concept: concept option,
  prove_premise: Proof.context -> thm -> term -> thm option,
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

(*the outer quantifiers and implications of the object logic as those of Pure, until there are n
  premises*)
fun rulify_conv n ctxt ct =
  if n <= Logic.count_prems (Thm.term_of ct) then Conv.all_conv ct
  else
    (case Thm.term_of ct of
      Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs _ =>
        Conv.arg_conv (Conv.abs_conv (rulify_conv n o #2) ctxt) ct
    | Const (\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ _ => Conv.arg_conv (rulify_conv (n - 1) ctxt) ct
    | \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>All _ for \<open>Abs _\<close>\<close>\<close>\<close> =>
        (Conv.rewr_conv all_rule then_conv rulify_conv n ctxt) ct
    | \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>implies for _ _\<close>\<close>\<close> =>
        (Conv.rewr_conv imp_rule then_conv rulify_conv n ctxt) ct
    | _ => raise CTERM ("rulify_conv", [ct]));

(*the premises that reading the conclusion as a rule can give: implications of Pure and of the
  object logic, under quantifiers*)
fun count_prems (Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs (_, _, t)) = count_prems t
  | count_prems (Const (\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ t) = 1 + count_prems t
  | count_prems \<^Const_>\<open>Trueprop for t\<close> = count_object_prems t
  | count_prems _ = 0
and count_object_prems \<^Const_>\<open>All _ for \<open>Abs (_, _, t)\<close>\<close> = count_object_prems t
  | count_object_prems \<^Const_>\<open>implies for _ t\<close> = 1 + count_object_prems t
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



(** xOF **)

local

(*the numbered positions where a fact is given*)
fun given_positions args =
  map_index (fn (j, arg) => Option.map (pair (j + 1)) arg) args |> map_filter I;

in

fun xOF ({concept, prove_premise, too_many, unfilled}: params) ctxt args rule =
  let
    val thy = Proof_Context.theory_of ctxt;
    val rule = Thm.transfer thy rule;
    val args = map (Option.map (apfst (Thm.transfer thy))) args;
    val n = length args;

    (* the positions *)

    val as_rule =
      if is_iff (Thm.prop_of rule) then
        iff_rule ctxt
          (Option.mapPartial (fn {iff_premise_count, ...} => iff_premise_count ctxt rule) concept)
          rule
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
      (case concept of
        NONE => []
      | SOME {is_concept_prop, ...} =>
          filter (fn (j, (fact, _)) =>
            is_concept_prop ctxt (Thm.prem_of read j) andalso
              is_concept_prop ctxt (Thm.prop_of fact)) given);
    val (k, others) =
      (case conceptual of [] => (NONE, []) | first :: rest => (SOME first, rest));
    val plain = filter_out (AList.defined (op =) conceptual o #1) given;

    (* filling one position *)

    (*the fact at position i fills premise number at of the rule: as it is, read as a rule, or
      by the premise that prove_premise proves from it*)
    fun discharge (i, (fact, pos)) at current =
      let
        fun fail () =
          error (unfilled ctxt
            {rule = rule, read = read, facts = args, i = i, fact = fact, pos = pos,
             current = current, at = at});
      in
        fact RSN (at, current)
        handle THM _ =>
          (Object_Logic.rulify ctxt fact RSN (at, current)
            handle THM _ =>
              (case prove_premise ctxt fact (Thm.prem_of current at) of
                SOME proved => (proved RSN (at, current) handle THM _ => fail ())
              | NONE => fail ()))
      end;

    (* the plain positions: all at once by OF, else from right to left, so that each fact meets
       its premise as read *)

    (*the rule, and for each plain position filled the premises that the filling added*)
    val (filled, added) =
      if null plain then (read, [])
      else
        (read OF
            map (fn j =>
              (case AList.lookup (op =) plain j of SOME (fact, _) => fact | NONE => Drule.asm_rl))
              (1 upto fold (Integer.max o #1) plain 0),
          map (fn (j, (fact, _)) => (j, Thm.nprems_of fact - 1)) plain)
        handle THM _ =>
          fold_rev (fn arg as (j, _) => fn (current, added) =>
              let val current' = discharge arg j current
              in (current', (j, Thm.nprems_of current' - Thm.nprems_of current) :: added) end)
            plain (read, []);
    (*where premise j of read now is: positions are filled from right to left, so only those left
      of it move it*)
    fun now j = j + fold (fn (p, m) => fn s => if p < j then s + m else s) added 0;

    (* the concept positions: k last, by the copy of the rule at its fact *)

    fun by hook (j, (fact, pos)) =
      hook {context = ctxt, fact = fact, i = now j, pos = pos}
        (fn ({i, ...}: fill) => discharge (j, (fact, pos)) i);
    val result =
      (case concept of
        NONE => filled
      | SOME {fill_premise, copy_rule, ...} =>
          fold_rev (by fill_premise) others filled
          |> (case k of NONE => I | SOME arg => by copy_rule arg));
  in
    if conclusion_read then Conv.fconv_rule (atomize_conv ctxt) result else result
  end;

end;

end;
