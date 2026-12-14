(*  Title:      forward_loop_detection.ML

Loops of rules that are used forwards: whether a rule that is about to be applied to a fact
repeats a round of steps whose repetition never ends and makes larger and larger facts.

A step applies a rule to a fact: the first premise of the rule is matched against the fact, the
other premises of the rule stay on the product, and the product is opened at the conjunctions
and universal quantifications at its head (the moves).  A chain is the sequence of steps that led
from a fact to a proposition.  A segment is a part of a chain; its composite is the one rule
A ==> S ==> B that the segment is.  The decision computes the facts from which the segment can
be repeated n times, D_1 = A, D_2, ...; where that sequence of domains becomes stable, the
substitution of one round shows whether the facts grow without end.  Nothing here knows what
the facts are about.

What the host must keep: a rule is applied wherever its first premise matches a fact; a
proposition that was taken apart is not taken apart again, and would give the same products.
*)

signature FORWARD_LOOP_DETECTION =
sig
  val canonical: term -> term
  val normal: Proof.context -> thm -> thm
  val quiet: Proof.context -> Proof.context
  val opening_rules: term -> thm list
  val open_moves: thm -> (thm list * thm) list
  val open_fact: thm -> thm list
  val can_grow: thm -> bool
  val can_deepen: thm -> bool
  type 'a step = {key: string * int, label: 'a, rule: thm, moves: thm list, prop: term}
  type 'a chain
  val used: 'a chain -> string * int -> bool
  val start: term -> 'a chain
  val restart: term -> 'a chain -> 'a chain
  type run
  val new_run: unit -> run
  val extend: run -> 'a step -> 'a chain -> 'a chain
  type 'a loop = {domain: term, image: term, start: term, round: 'a step list}
  val find_loop: Proof.context -> run -> {bound: int, accept: 'a loop -> bool} -> 'a chain ->
    string * int -> 'a loop option
  val round_origins: theory -> 'a loop -> {writers: int list, joiners: int list} option
end;

structure Forward_Loop_Detection: FORWARD_LOOP_DETECTION =
struct

(** facts **)

(*a term with its schematic variables named in the order in which they first occur: the same
  for terms that differ in the names of schematic variables only*)
fun canonical t =
  if Term.maxidx_of_term t = ~1 then t
  else
    let
      val instT =
        TVars.make (map_index (fn (i, v as (_, S)) => (v, TVar (("'a", i), S)))
          (rev (Term.add_tvars t [])));
      val t' = Term_Subst.instantiate (instT, Vars.empty) t;
      val inst =
        Vars.make (map_index (fn (i, v as (_, T)) => (v, Var (("x", i), T)))
          (rev (Term.add_vars t' [])));
    in Term_Subst.instantiate (TVars.empty, inst) t' end;

(*a theorem in the form of a fact that comes in: HHF, its outer parameters schematic, in
  beta-eta normal form*)
fun normal ctxt th =
  Raw_Simplifier.norm_hhf ctxt th |> Conv.fconv_rule Drule.beta_eta_conversion;

(*the rules that open a conclusion at its head, in order: a conjunction of HOL by its two
  sides, a universal quantification of HOL by spec; none for anything else*)
fun opening_rules (\<^Const_>\<open>Trueprop for \<^Const_>\<open>conj for _ _\<close>\<close>) =
      [@{thm conjunct1}, @{thm conjunct2}]
  | opening_rules (\<^Const_>\<open>Trueprop for \<^Const_>\<open>All _ for _\<close>\<close>) = [@{thm spec}]
  | opening_rules _ = [];

(*a theorem opened at the head of its conclusion as far as opening_rules go: each part in
  beta-eta normal form, with the rules that took it out, in order; its premises stay on every
  part*)
fun open_moves th =
  (case opening_rules (Thm.concl_of th) of
    [] => [([], Conv.fconv_rule Drule.beta_eta_conversion th)]
  | rules => rules |> maps (fn rule => map (apfst (cons rule)) (open_moves (th RS rule))));

fun open_fact th = map #2 (open_moves th);

(*a move by its opening rule: 1, 2 the sides of a conjunction, 0 a universal quantification*)
fun move_code th =
  if Thm.eq_thm_prop (th, @{thm conjunct1}) then 1
  else if Thm.eq_thm_prop (th, @{thm conjunct2}) then 2 else 0;



(** the composite of a segment **)

(*A segment composed into one: its first premise A, its other premises S, its conclusion B.
  fresh: the variables and type variables (a name of the latter starts with ') that a step
  brought in: a variable of a rule that its first premise does not bind, the variable of an
  opened universal quantification; the host never instantiates them, so they are frozen wherever
  a composite is unified.  mgu: every unification that made the composite was one of patterns,
  whose unifier is the most general one*)
type composite =
  {A: term, S: term list, B: term, fresh: indexname list, maxidx: int, mgu: bool};

fun norm_env env t = Envir.beta_eta_contract (Envir.norm_term env t);

fun fresh_name ((x, i): indexname) =
  if String.isPrefix "'" x then "'loop_fresh_" ^ unprefix "'" x ^ "_" ^ string_of_int i
  else "loop_fresh_" ^ x ^ "_" ^ string_of_int i;

fun freeze fresh =
  Term.map_aterms (fn t as Var (xi, T) =>
      if member (op =) fresh xi then Free (fresh_name xi, T) else t
    | t => t)
  #> Term.map_types (Term.map_type_tvar (fn (ai, S) =>
      if member (op =) fresh ai then TFree (fresh_name ai, S) else TVar (ai, S)));

fun thaw fresh =
  let val names = map (fn xi => (fresh_name xi, xi)) fresh in
    Term.map_types (Term.map_type_tfree (fn (a, S) =>
        (case AList.lookup (op =) names a of SOME ai => TVar (ai, S) | NONE => TFree (a, S))))
    #> Term.map_aterms (fn t as Free (n, T) =>
        (case AList.lookup (op =) names n of SOME xi => Var (xi, T) | NONE => t)
      | t => t)
  end;

fun incr_composite k ({A, S, B, fresh, maxidx, mgu}: composite) : composite =
  let val incr = Logic.incr_indexes ([], k) in
    {A = incr A, S = map incr S, B = incr B, fresh = map (fn (x, i) => (x, i + k)) fresh,
     maxidx = maxidx + k, mgu = mgu}
  end;

(*the context of every unification of the decision: it prints nothing*)
fun quiet ctxt =
  ctxt |> Context_Position.set_visible false
  |> Config.put Pattern.unify_trace_failure false
  |> Config.put Unify.unify_trace_simp false
  |> Config.put Unify.unify_trace_types false;

(*at most two unifiers of a pair, each with its constraints between flexible terms*)
fun some_unifiers ctxt maxidx tu =
  let val ctxt' = quiet ctxt in
    (case Seq.pull (Unify.unifiers (Context.Proof ctxt', Envir.empty maxidx, [tu])) of
      NONE => []
    | SOME (first, rest) =>
        first :: (case Seq.pull rest of NONE => [] | SOME (second, _) => [second]))
    handle TERM _ => [] | TYPE _ => []
  end;

fun the_unifier ctxt maxidx tu =
  (case some_unifiers ctxt maxidx tu of [(env, [])] => SOME env | _ => NONE);

(*the unifier of a pair of patterns (SOME NONE: there is none); NONE where the pair is not one
  of patterns*)
fun pattern_unifier ctxt maxidx tu =
  SOME (SOME (Pattern.unify (Context.Proof (quiet ctxt)) tu (Envir.empty maxidx)))
    handle Pattern.Unif => SOME NONE | Pattern.Pattern => NONE
      | TERM _ => SOME NONE | TYPE _ => SOME NONE;

fun prop_composite maxidx prop0 : composite =
  let
    val prop = Envir.beta_eta_contract prop0;
    val (P, R) =
      (case Logic.strip_imp_prems prop of
        P :: R => (P, R)
      | [] => raise TERM ("prop_composite", [prop]));
    val in_P = Term.add_var_names P [];
    val in_PT = map #1 (Term.add_tvars P []);
  in
    {A = P, S = R, B = Logic.strip_imp_concl prop,
     fresh =
       filter_out (member (op =) in_P) (Term.add_var_names prop []) @
       filter_out (member (op =) in_PT) (map #1 (Term.add_tvars prop [])),
     maxidx = Int.max (0, maxidx), mgu = true}
  end;

fun rule_composite th = prop_composite (Thm.maxidx_of th) (Thm.prop_of th);

(*C1, then C2 on the conclusion of C1*)
fun then_composite ctxt (C1: composite) (C2: composite) =
  let
    val C2' = incr_composite (#maxidx C1 + 1) C2;
    val fresh = #fresh C1 @ #fresh C2';
    val (frz, thw) = (freeze fresh, thaw fresh);
    val tu = (frz (#B C1), frz (#A C2'));
    val (unifier, by_patterns) =
      (case pattern_unifier ctxt (#maxidx C2') tu of
        SOME result => (result, true)
      | NONE => (the_unifier ctxt (#maxidx C2') tu, false));
  in
    unifier |> Option.map (fn env =>
        let val n = thw o norm_env env o frz in
          {A = n (#A C1), S = distinct (op aconv) (map n (#S C1 @ #S C2')), B = n (#B C2'),
           fresh = fresh, maxidx = Int.max (#maxidx C2', Envir.maxidx_of env),
           mgu = #mgu C1 andalso #mgu C2' andalso by_patterns}
        end)
  end;

(*a composite, then the moves that took a part of its conclusion*)
fun moves_composite ctxt moves C =
  fold (fn move => Option.mapPartial (fn C => then_composite ctxt C (rule_composite move)))
    moves (SOME C);

fun step_composite ctxt rule moves = moves_composite ctxt moves (rule_composite rule);

(*no abstraction and no applied variable*)
fun first_order t =
  Pattern.first_order t andalso not (Term.exists_subterm (fn Abs _ => true | _ => false) t);

fun occurrences xi t =
  fold_aterms (fn Var (yi, _) => (fn n => if xi = yi then n + 1 else n) | _ => I) t 0;

(*no variable applied to an argument: an instantiation makes no beta- or eta-redex, and the
  sizes of instances add up as for first-order terms*)
val unapplied = Pattern.first_order;

(*every fact is made smaller by the segment: then its repetition ends from every fact*)
fun shrinks ({A, B, ...}: composite) =
  unapplied A andalso unapplied B andalso size_of_term B < size_of_term A andalso
  forall (fn xi => occurrences xi B <= occurrences xi A) (Term.add_var_names B []);

(*the sum of f over the types of the atoms and binders of a term, and over the type that its
  binder gives each bound variable*)
fun sum_types f t =
  let
    fun bound Ts (Abs (_, T, b)) = bound (T :: Ts) b
      | bound Ts (t $ u) = bound Ts t + bound Ts u
      | bound Ts (Bound k) = f (nth Ts k)
      | bound _ _ = 0;
  in Term.fold_types (fn T => fn n => n + f T) t 0 + bound [] t end;

(*the symbols of a term: its atoms and abstractions, and those of the types that sum_types
  reads*)
fun symbols t = size_of_term t + sum_types Term.size_of_typ t;

(*the occurrences of a type variable, counted where the symbols count types*)
fun toccurrences ai =
  sum_types (fn T =>
    Term.fold_atyps (fn TVar (bi, _) => (fn n => if ai = bi then n + 1 else n) | _ => I) T 0);



(** the classes of rules **)

(*Whether a rule can make a fact larger.  It cannot when it is mp or bspec, or when it brings in
  no variable and no type variable, applies no variable in its first premise and conclusion,
  and its conclusion has no more symbols than its first premise and no variable or type variable
  more often.  Then no instance of its conclusion is larger than the instance of its first
  premise, and a segment none of whose steps can make a fact larger repeats only finitely often*)
fun can_grow rule =
  let
    val prop = Envir.beta_eta_contract (Thm.prop_of rule);
    fun is th = prop aconv Envir.beta_eta_contract (Thm.prop_of th);
    val {A, B, fresh, ...} = rule_composite rule;
  in
    not (is @{thm mp} orelse is @{thm bspec} orelse
      (null fresh andalso unapplied A andalso unapplied B andalso symbols B <= symbols A andalso
       forall (fn xi => occurrences xi B <= occurrences xi A) (Term.add_var_names B []) andalso
       forall (fn ai => toccurrences ai B <= toccurrences ai A) (map #1 (Term.add_tvars B []))))
  end;

(*the parts of a conclusion that a host goes on with: an implication gives the parts of its
  consequent (mp makes the antecedent a premise of its product, which is never taken apart), a
  conjunction those of each side*)
fun consequent_parts \<^Const_>\<open>implies for _ B\<close> = consequent_parts B
  | consequent_parts \<^Const_>\<open>conj for A B\<close> = consequent_parts A @ consequent_parts B
  | consequent_parts t = [t];

fun parts_of t = consequent_parts (the_default t (try HOLogic.dest_Trueprop t));

(*the greatest depth of each type variable below type constructors, in the parts of a
  proposition*)
fun tvar_depths t =
  let
    fun typ d (Type (_, Ts)) acc = fold (typ (d + 1)) Ts acc
      | typ d (TVar (ai, _)) acc = AList.map_default (op =) (ai, d) (fn e => Int.max (d, e)) acc
      | typ _ (TFree _) acc = acc;
  in
    fold (fn p => fold (fn (ai, d) => AList.map_default (op =) (ai, d) (fn e => Int.max (d, e)))
        (Term.fold_types (typ 0) p []))
      (parts_of t) []
  end;

(*the type variables that a step from E to E' puts deeper: those that stand in the parts of E'
  deeper than in the parts of E, or stand in the parts of E' and in none of E*)
fun deepened_tvars E E' =
  let val depths = tvar_depths E in
    tvar_depths E' |> map_filter (fn (ai, d') =>
      (case AList.lookup (op =) depths ai of
        SOME d => if d' > d then SOME ai else NONE
      | NONE => SOME ai))
  end;

(*whether a conclusion has, in one of its parts, a variable below a node of its own other than
  the head of the part: a place where a step by the rule puts into the parts a node above what
  it carried*)
fun writes_above B =
  parts_of B |> exists (fn p =>
    exists (fn a => not (is_Var a) andalso Term.exists_subterm is_Var a) (snd (strip_comb p)));

(*Whether a rule can make a fact deeper: the rules that a host asks find_loop about, and may
  withhold.  It cannot when it is mp or bspec, which take a fact apart, or when all of these
  hold: it brings in no variable and no type variable; it applies no variable in its first
  premise and its conclusion; its conclusion has no universal quantification, bounded or not;
  its first premise is no implication; no part of its conclusion has a variable below a node of
  the conclusion other than the head of the part; and the step from its first premise to its
  conclusion puts no type variable deeper*)
fun can_deepen rule =
  let
    val prop = Envir.beta_eta_contract (Thm.prop_of rule);
    fun is th = prop aconv Envir.beta_eta_contract (Thm.prop_of th);
    val {A, B, fresh, ...} = rule_composite rule;
    val quantifies =
      Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>All\<close> orelse c = \<^const_name>\<open>Ball\<close>) B;
    val reads_implication = can (HOLogic.dest_imp o HOLogic.dest_Trueprop) A;
  in
    not (is @{thm mp} orelse is @{thm bspec} orelse
      (null fresh andalso unapplied A andalso unapplied B andalso not quantifies andalso
       not reads_implication andalso not (writes_above B) andalso
       null (deepened_tvars A B)))
  end;



(** steps and chains **)

(*A step: the rule that was applied, by a key that tells the rules of the host apart and with
  a label supplied by the host; the moves that took its part out; prop: what it gave*)
type 'a step = {key: string * int, label: 'a, rule: thm, moves: thm list, prop: term};

fun step_code ({key, moves, ...}: 'a step) = (key, map move_code moves);

fun key_name (n, i) = n ^ "#" ^ string_of_int i;

(*The steps that led from the proposition base to a proposition, each by its depth, the number
  of steps up to it.  larger: the depth of the last step by a rule that can make a fact larger,
  0 if none; uses: for each rule, by the name of its key, the depths of the propositions that
  it was applied to, the nearest first, four at most; a rule used before the chain began again
  (restart) is there with no depth.  stamp: tells the chains apart*)
datatype 'a chain = Chain of
 {stamp: int, depth: int, base: term, larger: int, steps: 'a step Inttab.table,
  uses: int list Symtab.table};

(*whether the rule of the key was used on the chain, or before it began again*)
fun used (Chain {uses, ...}) key = Symtab.defined uses (key_name key);

fun begin_chain base uses =
  Chain {stamp = serial (), depth = 0, base = base, larger = 0, steps = Inttab.empty,
    uses = uses};

fun start base = begin_chain base Symtab.empty;

(*a chain that begins again at base, where a step from the proposition before cannot be made
  again: no step is kept; the keys of the rules used stay, so that used still finds them*)
fun restart base (Chain {uses, ...}) = begin_chain base (Symtab.map (K (K [])) uses);


(** a step made again on a proposition **)

(*a part of a conclusion by the code of the move that took it*)
fun open_code 1 \<^Const_>\<open>Trueprop for \<^Const_>\<open>conj for A _\<close>\<close> = SOME (HOLogic.mk_Trueprop A)
  | open_code 2 \<^Const_>\<open>Trueprop for \<^Const_>\<open>conj for _ B\<close>\<close> = SOME (HOLogic.mk_Trueprop B)
  | open_code 0 (t as \<^Const_>\<open>Trueprop for \<^Const_>\<open>All T for P\<close>\<close>) =
      SOME (HOLogic.mk_Trueprop
        (Envir.beta_eta_contract (P $ Var (("x", Term.maxidx_of_term t + 1), T))))
  | open_code _ _ = NONE;

(*a step made again on a conclusion, by matching as the host does: the conclusion of the part it
  took, or NONE where the rule does not apply*)
fun dry_step thy ({rule, moves, ...}: 'a step) t =
  let
    val prop = Logic.incr_indexes ([], Term.maxidx_of_term t + 1) (Thm.prop_of rule);
    val P = Envir.beta_eta_contract (hd (Logic.strip_imp_prems prop));
  in
    (case try (Pattern.match thy (P, t)) (Vartab.empty, Vartab.empty) of
      NONE => NONE
    | SOME (tyenv, tenv) =>
        let
          val env = Envir.Envir {maxidx = Term.maxidx_of_term prop, tenv = tenv, tyenv = tyenv};
          val Q = Envir.beta_eta_contract (Envir.norm_term env (Logic.strip_imp_concl prop));
        in fold (fn move => Option.mapPartial (open_code (move_code move))) moves (SOME Q) end)
  end;

(*Where each node of a fact made again in a round comes from.  A tree of the shape of the term
  (an application has two children, its function and its argument; an abstraction one, its
  body; an atom none), each node labelled with the step of the round that put it above a growing
  variable inside the terms of the fact.  0: the domain the round is made from; ~1: a node
  outside the terms, or above no growing variable*)
datatype origin = Origin of int * origin list;

fun written i (t $ u) = Origin (i, [written i t, written i u])
  | written i (Abs (_, _, b)) = Origin (i, [written i b])
  | written i _ = Origin (i, []);

fun origin_at org [] = org
  | origin_at (Origin (_, cs)) (k :: ks) = origin_at (nth cs k) ks;

fun fits (t $ u) (Origin (_, [a, b])) = fits t a andalso fits u b
  | fits (Abs (_, _, b)) (Origin (_, [c])) = fits b c
  | fits (_ $ _) _ = false
  | fits (Abs _) _ = false
  | fits _ (Origin (_, [])) = true
  | fits _ _ = false;

(*the place of the first occurrence of each variable of a term*)
fun var_paths t =
  let
    fun go path (Var (xi, _)) acc =
          if AList.defined (op =) acc xi then acc else (xi, rev path) :: acc
      | go path (t $ u) acc = go (1 :: path) u (go (0 :: path) t acc)
      | go path (Abs (_, _, b)) acc = go (0 :: path) b acc
      | go _ _ acc = acc;
  in go [] t [] end;

(*a conclusion of a rule instantiated: its own nodes written by step i, the values of its
  variables with the origins of the places the first premise matched them at*)
fun instantiate_origins i (tyenv, tenv) source Q =
  let
    val instT = Envir.norm_type tyenv;
    fun go (Var (xi, T)) =
          (case Vartab.lookup tenv xi of
            SOME (_, u) => (u, (case source xi of SOME org => org | NONE => written i u))
          | NONE => (Var (xi, instT T), Origin (i, [])))
      | go (Const (c, T)) = (Const (c, instT T), Origin (i, []))
      | go (Free (x, T)) = (Free (x, instT T), Origin (i, []))
      | go (Bound k) = (Bound k, Origin (i, []))
      | go (Abs (x, T, b)) = let val (b', c) = go b in (Abs (x, instT T, b'), Origin (i, [c])) end
      | go (t $ u) =
          let val (t', a) = go t; val (u', b) = go u in (t' $ u', Origin (i, [a, b])) end;
  in go Q end;

(*beta normalisation and eta contraction, with the origins following the nodes*)
fun subst_bound_origins (arg, oarg) (body, obody) =
  let
    fun go lev (Bound k, org) =
          if k = lev then (Term.incr_boundvars lev arg, oarg)
          else if k > lev then (Bound (k - 1), org) else (Bound k, org)
      | go lev (Abs (x, T, b), Origin (l, [c])) =
          let val (b', c') = go (lev + 1) (b, c) in (Abs (x, T, b'), Origin (l, [c'])) end
      | go lev (t $ u, Origin (l, [a, b])) =
          let val (t', a') = go lev (t, a); val (u', b') = go lev (u, b)
          in (t' $ u', Origin (l, [a', b'])) end
      | go _ x = x;
  in go 0 (body, obody) end;

fun beta_origins (t $ u, Origin (l, [a, b])) =
      let
        val (t', a') = beta_origins (t, a);
        val (u', b') = beta_origins (u, b);
      in
        (case (t', a') of
          (Abs (_, _, body), Origin (_, [c])) =>
            beta_origins (subst_bound_origins (u', b') (body, c))
        | _ => (t' $ u', Origin (l, [a', b'])))
      end
  | beta_origins (Abs (x, T, b), Origin (l, [c])) =
      let val (b', c') = beta_origins (b, c) in (Abs (x, T, b'), Origin (l, [c'])) end
  | beta_origins x = x;

fun eta_origins (Abs (x, T, b), Origin (l, [c])) =
      let val (b', c') = eta_origins (b, c) in
        (case (b', c') of
          (f $ Bound 0, Origin (_, [cf, _])) =>
            if Term.is_dependent f then (Abs (x, T, b'), Origin (l, [c']))
            else (Term.incr_boundvars ~1 f, cf)
        | _ => (Abs (x, T, b'), Origin (l, [c'])))
      end
  | eta_origins (t $ u, Origin (l, [a, b])) =
      let val (t', a') = eta_origins (t, a); val (u', b') = eta_origins (u, b)
      in (t' $ u', Origin (l, [a', b'])) end
  | eta_origins x = x;

val normal_origins = eta_origins o beta_origins;

(*The labels after step i.  The frame (the implications and conjunctions above the parts, with
  their antecedents), the head of each part with its application spine, and inside the terms
  every node that stands above no growing variable are labelled ~1.  So a node keeps a label
  only while it stands above a growing variable inside the terms, and a node labelled ~1 before
  step i that stands there after it was put there by step i: written there, moved there from
  the frame or from the head of a part, or brought above the variable by a beta-reduction*)
fun path_origins growing i t org =
  let
    fun has u = Term.exists_subterm (fn Var (xi, _) => member (op =) growing xi | _ => false) u;
    fun frame (Origin (_, cs)) = Origin (~1, map frame cs);
    fun at above l = if above then (if l = ~1 then i else l) else ~1;
    fun inside (u $ v) (Origin (l, [a, b])) = Origin (at (has v) l, [inside u a, inside v b])
      | inside (Abs (_, _, b)) (Origin (l, [c])) = Origin (at (has b) l, [inside b c])
      | inside _ c = frame c;
    fun part (u $ v) (Origin (_, [ou, ov])) = Origin (~1, [part u ou, inside v ov])
      | part _ c = frame c;
    fun go (\<^Const_>\<open>implies for _ B\<close>) (Origin (_, [Origin (_, [_, oa]), ob])) =
          Origin (~1, [Origin (~1, [Origin (~1, []), frame oa]), go B ob])
      | go (\<^Const_>\<open>conj for A B\<close>) (Origin (_, [Origin (_, [_, oa]), ob])) =
          Origin (~1, [Origin (~1, [Origin (~1, []), go A oa]), go B ob])
      | go t c = part t c;
  in
    (case (t, org) of
      (\<^Const_>\<open>Trueprop for X\<close>, Origin (_, [_, ox])) => Origin (~1, [Origin (~1, []), go X ox])
    | _ => go t org)
  end;

(*the steps whose labels a fact marked by path_origins holds: the steps that put a node above a
  growing variable inside its terms*)
fun marked_writers (Origin (l, cs)) acc =
  fold marked_writers cs (if l > 0 then insert (op =) l acc else acc);

(*the steps that join what grows with other terms: a step whose label stands on an application
  of a head to arguments of which one holds a growing variable and another holds none, in a
  fact marked by path_origins*)
fun joining growing (t, org) =
  let
    fun has u = Term.exists_subterm (fn Var (xi, _) => member (op =) growing xi | _ => false) u;
    fun spine (u $ v) (Origin (l, [a, b])) args = spine u a ((l, v, b) :: args)
      | spine u c args = ((u, c), args);
    fun go (t as _ $ _) org acc =
          let
            val ((h, oh), args) = spine t org [];
            val joins =
              exists (fn (_, v, _) => has v) args andalso
              exists (fn (_, v, _) => not (has v)) args;
            val acc' =
              if joins then fold (fn (l, _, _) => if l > 0 then insert (op =) l else I) args acc
              else acc;
          in fold (fn (_, v, b) => go v b) args (go h oh acc') end
      | go (Abs (_, _, b)) (Origin (_, [c])) acc = go b c acc
      | go _ _ acc = acc;
  in go t org [] end;

(*a step made again, as dry_step makes it, with the origins of the nodes of its result; NONE
  where the step does not apply or the origins cannot be followed*)
fun dry_step_origins thy (step as {rule, moves, ...}: 'a step) i (t, org) =
  let
    val prop = Logic.incr_indexes ([], Term.maxidx_of_term t + 1) (Thm.prop_of rule);
    val P = Envir.beta_eta_contract (hd (Logic.strip_imp_prems prop));
    val env = Pattern.match thy (P, t) (Vartab.empty, Vartab.empty);
    val paths = var_paths P;
    fun source xi = Option.map (origin_at org) (AList.lookup (op =) paths xi);
    val QO = normal_origins (instantiate_origins i env source (Logic.strip_imp_concl prop));
    fun move m (u, ou) =
      (case (move_code m, u) of
        (1, \<^Const_>\<open>Trueprop for \<^Const_>\<open>conj for A _\<close>\<close>) =>
          (HOLogic.mk_Trueprop A, Origin (i, [Origin (i, []), origin_at ou [1, 0, 1]]))
      | (2, \<^Const_>\<open>Trueprop for \<^Const_>\<open>conj for _ B\<close>\<close>) =>
          (HOLogic.mk_Trueprop B, Origin (i, [Origin (i, []), origin_at ou [1, 1]]))
      | (0, \<^Const_>\<open>Trueprop for \<^Const_>\<open>All T for Q\<close>\<close>) =>
          let
            val x = Var (("x", Term.maxidx_of_term u + 1), T);
            val (b, ob) =
              normal_origins (Q $ x, Origin (i, [origin_at ou [1, 1], Origin (i, [])]));
          in (HOLogic.mk_Trueprop b, Origin (i, [Origin (i, []), ob])) end
      | _ => raise Match);
    val (u, ou) = fold move moves QO;
  in
    (case dry_step thy step t of
      SOME u' => if u aconv u' andalso fits u ou then SOME (u, ou) else NONE
    | NONE => NONE)
  end
  handle Pattern.MATCH => NONE | Match => NONE | Subscript => NONE | TERM _ => NONE;



(** growth **)

(*the variables that a term applies to an argument*)
fun applied_vars t =
  let
    fun go t acc =
      (case strip_comb t of
        (Var (xi, _), args as _ :: _) => fold go args (insert (op =) xi acc)
      | (Abs (_, _, body), args) => fold go args (go body acc)
      | (_, args) => fold go args acc);
  in go t [] end;

(*the variables of the first premise of a rule that the rule applies to an argument*)
fun heads_of rule =
  let val prop = Envir.beta_eta_contract (Thm.prop_of rule) in
    inter (op =) (Term.add_var_names (hd (Logic.strip_imp_prems prop)) []) (applied_vars prop)
  end;

(*the variables at places that no instantiation of a variable can remove: below constants, free
  variables, abstractions and the variables of fresh only, which the host never instantiates;
  each with whether an argument lies on the way*)
fun rigid_vars fresh proper t acc =
  (case strip_comb t of
    (Abs (_, _, body), []) => rigid_vars fresh proper body acc
  | (Var (xi, _), args) =>
      if member (op =) fresh xi then fold (rigid_vars fresh true) args ((xi, proper) :: acc)
      else (xi, proper) :: acc
  | (Const _, args) => fold (rigid_vars fresh true) args acc
  | (Free _, args) => fold (rigid_vars fresh true) args acc
  | _ => acc);

(*the type variables at such places: in the types of the constants, free variables, variables of
  fresh and abstractions there, and of the variables there that are applied to nothing*)
fun rigid_tvars fresh t acc =
  (case strip_comb t of
    (Abs (_, T, body), []) => rigid_tvars fresh body (Term.add_tvarsT T acc)
  | (Var (xi, T), args) =>
      if member (op =) fresh xi then fold (rigid_tvars fresh) args (Term.add_tvarsT T acc)
      else if null args then Term.add_tvarsT T acc else acc
  | (Const (_, T), args) => fold (rigid_tvars fresh) args (Term.add_tvarsT T acc)
  | (Free (_, T), args) => fold (rigid_tvars fresh) args (Term.add_tvarsT T acc)
  | _ => acc);

(*whether a graph of edges (x, y, _) leads from x to y*)
fun reach_in es x y =
  let
    fun dfs _ [] = false
      | dfs seen (z :: zs) =
          z = y orelse
          (if member (op =) seen z then dfs seen zs
           else
             dfs (z :: seen) (map_filter (fn (a, b, _) => if a = z then SOME b else NONE) es @ zs));
  in dfs [] [x] end;

(*the graph of a substitution theta on the variables of D: an edge x -> y where y stands in
  x theta at a rigid place, with whether an argument lies on the way*)
fun theta_graph fresh D tenv =
  let
    val vs = Term.add_vars D [];
    fun img (xi, T) = (case Vartab.lookup tenv xi of SOME (_, t) => t | NONE => Var (xi, T));
  in
    {vs = vs, img = img,
     edges =
       vs |> maps (fn v => map (fn (yi, p) => (#1 v, yi, p)) (rigid_vars fresh false (img v) []))}
  end;

(*the variables at rigid places of D on a cycle of the graph through an edge that passes an
  argument: the growth of terms*)
fun growth_cycle fresh D vs edges =
  let val V = map #1 vs in
    distinct (op =) (map #1 (rigid_vars fresh false D []))
    |> filter (fn w => edges |> exists (fn (u, v, p) =>
        p andalso member (op =) V v andalso reach_in edges w u andalso reach_in edges v w))
  end;

(*Under D => D theta, with prems added at each round, the propositions grow without end: a
  variable at a rigid place of D lies on a cycle of the graph of theta through an edge with an
  argument on the way; or a type variable lies on such a cycle; or a premise has, at a rigid
  place, a variable that the round brings in, or a variable or type variable from which one is
  reached.  fresh: what the round brings in*)
fun grows D (tyenv, tenv) prems fresh =
  let
    val {vs, img, edges} = theta_graph fresh D tenv;
    val V = map #1 vs;
    val reach = reach_in edges;
    val by_terms = not (null (growth_cycle fresh D vs edges));
    val tvs = Term.add_tvars D [];
    fun timg (ai, S) = (case Vartab.lookup tyenv ai of SOME (_, T) => T | NONE => TVar (ai, S));
    val tedges =
      tvs |> maps (fn a =>
        let val T = timg a
        in map (fn b => (#1 a, #1 b, not (is_TVar T))) (Term.add_tvarsT T []) end);
    val by_types = tedges |> exists (fn (u, v, p) => p andalso reach_in tedges v u);
    val direct =
      vs |> filter (fn v =>
        exists (fn (yi, _) => member (op =) fresh yi) (rigid_vars fresh false (img v) []))
      |> map #1;
    val reaching = V |> filter (fn x => exists (fn d => reach x d) direct);
    val by_premises_terms =
      prems |> exists (fn s =>
        exists (fn (yi, _) => member (op =) fresh yi orelse member (op =) reaching yi)
          (rigid_vars fresh false s []));
    val direct_T =
      tvs |> filter (fn a =>
        exists (fn (bi, _) => member (op =) fresh bi) (Term.add_tvarsT (timg a) []))
      |> map #1;
    val reaching_T =
      map #1 tvs |> filter (fn a => exists (fn d => a = d orelse reach_in tedges a d) direct_T);
    val by_premises_types =
      prems |> exists (fn s =>
        exists (fn (bi, _) => member (op =) fresh bi orelse member (op =) reaching_T bi)
          (rigid_tvars fresh s []));
  in by_terms orelse by_types orelse by_premises_terms orelse by_premises_types end;

(*the variables of a domain D whose values grow without end when the round from D to its image
  repeats: those from which the graph reaches a variable of a cycle of the growth of terms; none
  where the round grows only in types or in premises*)
fun growing_vars thy D image =
  (case try (Pattern.match thy (D, image)) (Vartab.empty, Vartab.empty) of
    NONE => []
  | SOME (_, tenv) =>
      let
        val fresh = subtract (op =) (Term.add_var_names D []) (Term.add_var_names image []);
        val {vs, edges, ...} = theta_graph fresh D tenv;
        val cycle = growth_cycle fresh D vs edges;
      in filter (fn x => exists (reach_in edges x) cycle) (map #1 vs) end);



(** the decision of a segment **)

(*the domains of a segment: D_1 = A; D_(n+1) the most general instance of A whose image is an
  instance of D_n, the facts from which the segment goes n + 1 times*)
datatype domains =
  Start
| Open of {domains: term list, length: int, size: int option}
    (*D_n, ..., D_1; n; the size of D_n where it is first-order*)
| Stable of (term * term) option    (*D_n = D_(n+1): the domain, and its image where it grows*)
| Empty    (*no fact lets the segment go once more*)
| Unfit    (*a variable that no match binds, or a segment that makes every fact smaller*)
| Gave_up;

fun open_domains Ds =
  Open {domains = Ds, length = length Ds,
    size =
      (case Ds of D :: _ => if first_order D then SOME (size_of_term D) else NONE | [] => NONE)};

fun next_domain ctxt ({A, S, B, fresh, maxidx, ...}: composite) D =
  let
    val thy = Proof_Context.theory_of ctxt;
    val D' = Logic.incr_indexes ([], Int.max (maxidx, Term.maxidx_of_term D) + 1) D;
    val (frz, thw) = (freeze fresh, thaw fresh);
    val frozen = map fresh_name fresh;
    (*a pair of patterns without a unifier has none; a pair that is not one of patterns and for
      which the search of Unify finds none may have one beyond its bound: the decision gives up*)
    val tu = (frz B, D');
    val unifiers =
      (case pattern_unifier ctxt (Term.maxidx_of_term D') tu of
        SOME (SOME env) => SOME [(env, [])]
      | SOME NONE => SOME []
      | NONE =>
          (case some_unifiers ctxt (Term.maxidx_of_term D') tu of
            [] => NONE
          | us => SOME us));
  in
    (case unifiers of
      SOME [] => Empty
    | SOME [(env, [])] =>
        let val Dn = norm_env env A in
          if Term.exists_subterm (fn Free (n, _) => member (op =) frozen n | _ => false) Dn
            orelse exists (fn (a, _) => member (op =) frozen a) (Term.add_tfrees Dn [])
          then Empty
          else if canonical Dn aconv canonical D then
            let
              val image = thw (norm_env env (frz B));
              val prems = map (thw o norm_env env o frz) S;
            in
              (case try (Pattern.match thy (Dn, image)) (Vartab.empty, Vartab.empty) of
                SOME theta =>
                  Stable
                    (if grows Dn theta prems fresh
                     then SOME (Dn, Logic.list_implies (prems, image)) else NONE)
              | NONE => Gave_up)
            end
          else open_domains [Dn]
        end
    | _ => Gave_up)
  end;

(*the segments ending at the propositions of a run, read upward from the proposition: each with
  its composite, made from the composite of the segment without its first step, and its
  domains*)
datatype trie = Trie of
 {segment: composite option lazy option,    (*NONE: the empty segment*)
  children: (((string * int) * int list) * trie) list Unsynchronized.ref,
  domains: domains Unsynchronized.ref};

fun new_trie segment =
  Trie {segment = segment, children = Unsynchronized.ref [], domains = Unsynchronized.ref Start};

(*the segment of a node of the tree with one more step in front*)
fun trie_child ctxt (Trie {segment, children, ...}) (step as {rule, moves, ...}: 'a step) =
  let val code = step_code step in
    (case AList.lookup (op =) (! children) code of
      SOME t => t
    | NONE =>
        let
          val composite = Lazy.lazy (fn () =>
            let val C = step_composite ctxt (normal ctxt rule) moves in
              (case segment of
                NONE => C
              | SOME rest =>
                  Option.mapPartial (fn C1 =>
                    Option.mapPartial (then_composite ctxt C1) (Lazy.force rest)) C)
            end);
          val t = new_trie (SOME composite);
        in Unsynchronized.change children (cons (code, t)); t end)
  end;

(*the child of a node of the tree, where the run has made it*)
fun trie_lookup (Trie {children, ...}) code = AList.lookup (op =) (! children) code;

fun trie_domains (Trie {domains, ...}) = domains;

(*the composite of the segment of a node of the tree, where it has one*)
fun trie_composite (Trie {segment, ...}) = Option.mapPartial Lazy.force segment;

(*the decision of a segment gave up: its composite or a domain needs a unification with
  several unifiers or with constraints between flexible terms*)
fun gave_up (Trie {segment, domains, ...}) =
  (case segment of SOME C => is_none (Lazy.force C) | NONE => false) orelse
  (case ! domains of Gave_up => true | _ => false);

(*the number of domains up to which the decision from the fact first is exact*)
fun domains_bound first =
  2 * (size_of_term first + Term.fold_types (fn T => fn n => n + Term.size_of_typ T) first 0) + 2;

(*Whether the repetition of the segment from the fact first never ends and keeps making larger
  propositions.  The answer: the domain where the segment goes for ever, and its image with
  the premises that a round adds.  The domains are followed up to domains_bound first*)
fun decide ctxt (Trie {segment, domains, ...}) first =
  (case Option.mapPartial Lazy.force segment of
    NONE => (if is_some segment then domains := Gave_up else (); NONE)
  | SOME C =>
      let
        val thy = Proof_Context.theory_of ctxt;
        val size = size_of_term first;
        val bound = domains_bound first;
        fun generalises D =
          Pattern.matches thy (Logic.incr_indexes ([], Term.maxidx_of_term first + 1) D, first);
        fun go () =
          (case ! domains of
            Start =>
              let
                val in_A = Term.add_var_names (#A C) [];
                (*every variable is one that the match of A binds, or fresh*)
                val sane =
                  not (exists (member (op =) (#fresh C)) in_A) andalso
                  not (exists (fn (ai, _) => member (op =) (#fresh C) ai)
                    (Term.add_tvars (#A C) [])) andalso
                  forall (fn xi => member (op =) in_A xi orelse member (op =) (#fresh C) xi)
                    (fold Term.add_var_names (#B C :: #S C) []);
              in
                domains := (if sane andalso not (shrinks C) then open_domains [#A C] else Unfit);
                go ()
              end
          | Stable (SOME (D, image)) => if generalises D then SOME (D, image) else NONE
          | Open {domains = Ds as D :: _, length = n, size = size_D} =>
              if n > bound orelse (case size_D of SOME m => m > size | NONE => false)
                orelse not (generalises D)
              then NONE
              else
                (domains :=
                  (case next_domain ctxt C D of
                    Open {domains = [Dn], ...} => open_domains (Dn :: Ds)
                  | c => c);
                 go ())
          | _ => NONE);
      in go () end);



(** the loop that a rule would repeat **)

(*What one run of a host has found, for all its chains: the segments read upward from a
  proposition, each with its composite and its decision; the segments decided with their
  applied variables fixed, by the domains of the segment and the values; by the stamp of a
  chain, the lengths of the segments ending at it whose repetition is known to end or to repeat
  its propositions; of a rule, by its key: whether it can make a fact larger, and the variables
  of its first premise that it applies*)
datatype run = Run of
 {segments: trie,
  specials: (domains Unsynchronized.ref * term list * trie) list Unsynchronized.ref,
  ending: int list Inttab.table Unsynchronized.ref,
  growing: bool Symtab.table Unsynchronized.ref,
  applied: indexname list Symtab.table Unsynchronized.ref};

fun new_run () =
  Run {segments = new_trie NONE, specials = Unsynchronized.ref [],
    ending = Unsynchronized.ref Inttab.empty, growing = Unsynchronized.ref Symtab.empty,
    applied = Unsynchronized.ref Symtab.empty};

fun memo table f key =
  (case Symtab.lookup (! table) (key_name key) of
    SOME x => x
  | NONE =>
      let val x = f () in Unsynchronized.change table (Symtab.update (key_name key, x)); x end);

(*a chain with one more step*)
fun extend (Run {ending, growing, ...}) (step as {key, rule, ...}: 'a step)
    (Chain {stamp, depth, base, larger, steps, uses}) =
  let
    val code = step_code step;
    (*a segment known to end at the chain gives the segment of its length ending at the new
      chain where the new step is the step at its start*)
    fun starts_with L =
      (case Inttab.lookup steps (depth + 1 - L) of
        SOME step' => step_code step' = code
      | NONE => false);
    val carried =
      filter (fn L => L <= depth andalso starts_with L) (these (Inttab.lookup (! ending) stamp));
    val stamp' = serial ();
    val _ =
      if null carried then () else Unsynchronized.change ending (Inttab.update (stamp', carried));
  in
    Chain {stamp = stamp', depth = depth + 1, base = base,
      larger = if memo growing (fn () => can_grow rule) key then depth + 1 else larger,
      steps = Inttab.update (depth + 1, step) steps,
      uses = Symtab.map_default (key_name key, []) (fn ds => take 4 (depth :: ds)) uses}
  end;

(*A loop: domain, image: the propositions from which its round repeats for ever, and what a
  round makes of them, with the premises that it adds; the round as it ran: start, the
  proposition where it began, and its steps*)
type 'a loop = {domain: term, image: term, start: term, round: 'a step list};

(*The loop that the rule of key, about to be applied to the proposition at the end of the chain,
  would repeat.  For each of the nearest four uses of the rule on the chain, the segment of
  steps since that use is decided: whether its repetition from the fact where it began never
  ends and makes larger and larger facts (decide; where that gives no growing variable, once
  more with the variables that the rules of the segment apply fixed to their values of the
  round that ran).  The first such loop that accept takes is given.  bound: the size past
  which the host makes no proposition; a segment whose steps do not apply once more from the
  proposition below that size is passed over*)
fun find_loop ctxt (Run {segments, specials, ending, applied, ...}) {bound, accept}
    (Chain {stamp, depth = dN, base, larger, steps, uses}) key =
  (case Symtab.lookup uses (key_name key) of
    NONE => NONE
  | SOME ms =>
      let
        val thy = Proof_Context.theory_of ctxt;
        fun step_at d = the (Inttab.lookup steps d);
        fun prop_at d = if d = 0 then base else #prop (step_at d);
        fun concl_at d = Logic.strip_imp_concl (prop_at d);
        val now = concl_at dN;
        fun code_at d = step_code (step_at d);
        fun heads_at d =
          let val {key, rule, ...} = step_at d in memo applied (fn () => heads_of rule) key end;
        (*the segment from the use at depth m is known to end*)
        fun ends m =
          Unsynchronized.change ending (Inttab.map_default (stamp, []) (insert (op =) (dN - m)));
        fun rotated m = member (op =) (these (Inttab.lookup (! ending) stamp)) (dN - m);
        (*the decision said no, and exactly: the composite made by unifications of patterns and
          first-order, and the domains not cut off before an answer*)
        fun exact trie c =
          (case trie_composite trie of
            SOME {A, S, B, mgu, ...} => mgu andalso forall first_order (A :: B :: S)
          | NONE => false) andalso
          (case ! (trie_domains trie) of
            Empty => true
          | Stable _ => true
          | Open {length, ...} => length <= domains_bound c
          | Unfit => (case trie_composite trie of SOME C => shrinks C | NONE => false)
          | _ => false);
        fun stable_none trie =
          (case ! (trie_domains trie) of Stable NONE => true | _ => false);
        (*the steps of the segment apply once more from the proposition*)
        fun once_more m =
          let
            fun go d t =
              d > dN orelse size_of_term t > bound orelse
              (case dry_step thy (step_at d) t of SOME t' => go (d + 1) t' | NONE => false);
          in go (m + 1) now end;
        (*the decision of the segment is there: its node of the tree exists, decided*)
        fun memoised m =
          let
            fun go d trie =
              if d <= m then (case ! (trie_domains trie) of Start => false | _ => true)
              else
                (case trie_lookup trie (code_at d) of
                  SOME t => go (d - 1) t
                | NONE => false);
          in go dN segments end;
        fun periodic k n =
          n mod k = 0 andalso
          forall (fn i => code_at (dN - i) = code_at (dN - i mod k)) (0 upto n - 1);
        fun trie_of m =
          fold (fn d => fn trie => trie_child ctxt trie (step_at d)) (rev (m + 1 upto dN))
            segments;
        (*the segment from the use at depth m with the variables that its rules apply fixed to
          the values they had in the round that ran, where all are closed and the steps apply
          once more from the proposition with the same values*)
        fun special m trie c =
          let
            val ds = m + 1 upto dN;
            fun head_match d t =
              let val {rule, moves, ...} = step_at d in
                if null (heads_at d) then
                  {values = [], env = Envir.empty (Thm.maxidx_of rule), prop = Thm.prop_of rule,
                   moves = moves}
                else
                  let
                    val k = Term.maxidx_of_term t + 1;
                    val prop = Logic.incr_indexes ([], k) (Thm.prop_of rule);
                    val P = Envir.beta_eta_contract (hd (Logic.strip_imp_prems prop));
                    val hs = map (fn (x, i) => (x, i + k)) (heads_at d);
                    val (tyenv, tenv) = Pattern.match thy (P, t) (Vartab.empty, Vartab.empty);
                    val vars = filter (fn (xi, _) => member (op =) hs xi) (Term.add_vars P []);
                    val tvs = fold (fn (_, T) => Term.add_tvarsT T) vars [];
                    val env =
                      Envir.Envir {maxidx = Term.maxidx_of_term prop,
                        tenv = Vartab.make (map_filter (fn (xi, _) =>
                          Option.map (pair xi) (Vartab.lookup tenv xi)) vars),
                        tyenv = Vartab.make (map_filter (fn (ai, _) =>
                          Option.map (pair ai) (Vartab.lookup tyenv ai)) tvs)};
                  in
                    {values =
                       map (fn v => Envir.beta_eta_contract (Envir.norm_term env (Var v))) vars,
                     env = env, prop = prop, moves = moves}
                  end
              end;
            fun matched d = head_match d (concl_at (d - 1));
            fun same_again (vss: term list list) =
              let
                fun go [] _ _ = true
                  | go (d :: ds') (vs :: vss') t =
                      size_of_term t > bound orelse
                      (case try (head_match d) t of
                        SOME {values, ...} =>
                          eq_list (op aconv) (values, vs) andalso
                          (case dry_step thy (step_at d) t of
                            SOME t' => go ds' vss' t'
                          | NONE => false)
                      | NONE => false)
                  | go _ [] _ = true;
              in go ds vss now end;
            fun composite_of {env, prop, moves, values = _: term list} =
              let val prop' = Envir.beta_eta_contract (Envir.norm_term env prop) in
                moves_composite ctxt moves (prop_composite (Term.maxidx_of_term prop') prop')
              end;
            fun closed v = not (Term.exists_subterm is_Var v) andalso null (Term.add_tvars v []);
          in
            if forall (null o heads_at) ds then NONE
            else
              (case try (map matched) ds of
                NONE => NONE
              | SOME parts =>
                  let val values = maps #values parts in
                    if not (forall closed values andalso same_again (map #values parts))
                    then NONE
                    else
                      let
                        val domains = trie_domains trie;
                        val trie' =
                          (case
                            find_first (fn (r, vs, _) =>
                              r = domains andalso eq_list (op aconv) (vs, values)) (! specials)
                           of
                            SOME (_, _, t) => t
                          | NONE =>
                              let
                                val composite =
                                  (case try (map composite_of) parts of
                                    SOME (C :: Cs) =>
                                      fold (fn C2 => Option.mapPartial (fn C1 =>
                                          Option.mapPartial (then_composite ctxt C1) C2)) Cs C
                                  | _ => NONE);
                                val t = new_trie (SOME (Lazy.value composite));
                              in Unsynchronized.change specials (cons (domains, values, t)); t end);
                      in decide ctxt trie' c end
                  end)
          end;
        fun test m =
          let
            val trie = trie_of m;
            val c = concl_at m;
            fun seen (D, image) = not (null (growing_vars thy D (Logic.strip_imp_concl image)));
          in
            (case decide ctxt trie c of
              SOME found =>
                if seen found then SOME found
                else
                  (case special m trie c of
                    SOME found' => SOME (if seen found' then found' else found)
                  | NONE => SOME found)
            | NONE =>
                (case
                  (if gave_up trie orelse stable_none trie then special m trie c else NONE)
                 of
                  SOME found => SOME found
                | NONE => (if exact trie c then ends m else (); NONE)))
          end;
        (*kept: the lengths of the segments passed over; a segment that repeats one of them is
          passed over too*)
        fun search [] _ = NONE
          | search (m :: ms') kept =
              let val n = dN - m in
                if exists (fn k => periodic k n) kept then search ms' kept
                else if rotated m then (ends m; search ms' (kept @ [n]))
                else if larger <= m then search ms' (kept @ [n])
                else if not (memoised m orelse once_more m) then
                  (ends m; search ms' (kept @ [n]))
                else
                  (case test m of
                    SOME (D, image) =>
                      let
                        val loop =
                          {domain = D, image = image, start = prop_at m,
                           round = map step_at (m + 1 upto dN)};
                      in if accept loop then SOME loop else search ms' (kept @ [n]) end
                  | NONE => search ms' (kept @ [n]))
              end;
      in search ms [] end);

(*The round of a loop made again on its domain, each node of the fact followed from the step
  that put it above a growing variable inside the terms of the fact.  writers: the steps of the
  round, counted from 1, that put such a node; joiners: those that joined what grows with other
  terms.  NONE where the steps cannot be made again so or the nodes cannot be followed*)
fun round_origins thy ({domain = D, image, round, ...}: 'a loop) =
  let
    val growing = growing_vars thy D (Logic.strip_imp_concl image);
    fun origins [] _ E = SOME E
      | origins (step :: steps) k (t, org) =
          (case dry_step_origins thy step k (t, org) of
            SOME (u, ou) => origins steps (k + 1) (u, path_origins growing k u ou)
          | NONE => NONE);
  in
    (case origins round 1 (D, path_origins growing 0 D (written 0 D)) of
      SOME E =>
        (SOME {writers = marked_writers (#2 E) [], joiners = joining growing E}
          handle Subscript => NONE)
    | NONE => NONE)
  end;

end;
