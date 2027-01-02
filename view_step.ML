(*  Title:      view_step.ML

The step that inserts the views of major parents (SPEC_v4 part 3).  A concept that adds components
to its major parent has a type of its own, and its major parent is reached through a view
constant.  At reading, a term check at stage -200 puts the chain of major-parent views over an
argument whose concept, known before type inference, is a strict major descendant of the concept
that its position asks for.  At printing, an uncheck at stage 2 hides the views that reading puts
back.  Ported from the model round6/session_probe/HA_Model.thy: clause version v5, requirements (a)
and (b), and the early exits of SPEC_v4 3.8; not the model's rule for deferred nodes (SPEC_v4
3.3.6), which waits for Pure's deferred node interface (D 13).
*)

signature CONCEPT_VIEW_STEP =
sig
  val show_concepts: bool Config.T
  val enabled: bool Config.T
  val owner: Proof.context -> typ -> string option
  val raw_mentions: theory -> typ -> bool
  datatype result_class = Res of string option | Alone
  val constant_info: Proof.context -> string ->
    (string option list * result_class list) option
  val asked_type: Proof.context -> term -> int -> typ option
  val print_asked_type: Proof.context -> term -> int -> typ option
  val copy_written_types: Proof.context -> term list -> term list
  val insert_views: Proof.context -> term list -> term list
  val around: Proof.context -> (term list -> (term list * Proof.context) option) -> term list ->
    term list * Proof.context
  val hide: Proof.context -> term -> term
  val printing_known: Proof.context -> (unit -> term) -> term -> bool
end;

structure Concept_View_Step: CONCEPT_VIEW_STEP =
struct

(** options **)

(*zone D's display switch (SPEC_v4 3.6): on, every view prints*)
val show_concepts = Attrib.setup_config_bool \<^binding>\<open>show_concepts\<close> (K false);

(*for tests only, from ML: off, reading does not run the step; the design has no such switch*)
val enabled = Config.declare_bool ("concept_view_step", \<^here>) (K true);



(** the type layer's data (SPEC_v4 3.1) **)

(*owner: the concept that stores fields and has the outermost constructor of T*)
fun owner_of thy T = Option.map fst (Concept_Type.owner_of_type thy T);

(*chain(d, c): the major-parent views from concept d up to concept c, innermost first; [] for
  d = c; none if c is not a major ancestor of d*)
fun chain thy d c =
  if d = c then SOME []
  else
    (case Concept_Type.get_info thy d of
      SOME {scheme, ...} =>
        Option.map (map Term.dest_Const_name) (Concept_Type.views_to thy scheme c)
    | NONE => NONE);

fun below thy d c = is_some (chain thy d c);

(*the most specific of concepts on one chain; none for an incomparable pair (MODEL_Y:61-64)*)
fun most_specific _ [] = NONE
  | most_specific thy (c :: cs) =
      fold (fn c' => Option.mapPartial (fn d =>
        if below thy d c' then SOME d else if below thy c' d then SOME c' else NONE)) cs (SOME c);

(*view_source(v): v is the view of a major parent*)
fun is_view thy v = is_some (Concept_Type.major_view thy v);

(*the concept type of d: its constructor at dummy type arguments*)
fun concept_type thy d =
  let val c = Concept_Type.type_constructor thy d
  in Type (c, replicate (Sign.arity_number thy c) dummyT) end;



(** owners of types, abbreviations expanded by Isabelle **)

fun expand ctxt T = Proof_Context.cert_typ ctxt T handle ERROR _ => T;

fun owner ctxt T = owner_of (Proof_Context.theory_of ctxt) (expand ctxt T);

(*T, without type abbreviations, mentions a concept type*)
fun raw_mentions thy = Term.exists_subtype (is_some o owner_of thy);

(*T mentions a concept type*)
fun mentions ctxt T = raw_mentions (Proof_Context.theory_of ctxt) (expand ctxt T);

fun nth_domain ctxt i T =
  (case expand ctxt T of
    Type ("fun", [A, B]) => if i = 0 then SOME A else nth_domain ctxt (i - 1) B
  | _ => NONE);

fun range_after ctxt n T =
  if n = 0 then SOME T
  else
    (case expand ctxt T of
      Type ("fun", [_, B]) => range_after ctxt (n - 1) B
    | _ => NONE);



(** shapes at stage -200 (SPEC_v4 3.2) **)

(*position constraints: of an identifier (?p), of a binder (?p => dummy)*)
fun is_pos_type T =
  Type_Infer.is_paramT T orelse
    (case T of
      Type ("fun", [A, Type ("dummy", [])]) => Type_Infer.is_paramT A
    | _ => false);

fun is_pos (Const ("_type_constraint_", Type ("fun", [T, _]))) = is_pos_type T
  | is_pos _ = false;

fun written (c as Const ("_type_constraint_", Type ("fun", [T, _]))) =
      if is_pos c then NONE else SOME T
  | written _ = NONE;

fun strip_pos (t as (c $ u)) = if is_pos c then strip_pos u else t
  | strip_pos t = t;

(*head and arguments; a term under a written constraint is a head*)
fun spine t =
  let
    fun go (t as (c $ u)) args =
          if is_pos c orelse is_some (written c) then (t, args) else go c (u :: args)
      | go t args = (t, args);
  in go (strip_pos t) [] end;

fun atom_key (Free (x, _)) = SOME ("F" ^ x)
  | atom_key (Var (xi, _)) = SOME ("V" ^ Term.string_of_vname xi)
  | atom_key _ = NONE;



(** A0: the copying of the binder's written type into the type slot **)

(*a written type A1 => ... => An => R types each binder of a curried abstraction in turn; the walk
  passes position constraints and abstraction bodies, stops at anything else*)
fun copy_binder_types ctxt =
  let
    fun into T (t as (c $ u)) = if is_pos c then c $ into T u else t
      | into T (Abs (x, S, b)) =
          (case expand ctxt T of
            Type ("fun", [A, R]) =>
              Abs (x, if S = dummyT andalso mentions ctxt A then A else S, into R b)
          | _ => Abs (x, S, b))
      | into _ t = t;
    fun walk (c $ u) =
          (case written c of
            SOME T => c $ into T (walk u)
          | NONE => walk c $ walk u)
      | walk (Abs (x, T, b)) = Abs (x, T, walk b)
      | walk t = t;
  in map walk end;



(** the classification known before type inference (SPEC_v4 3.3) **)

(*a type that inference treats as open, as Type_Infer_Context.prepare_typ: a dummy, Type_Infer.anyT,
  an inference parameter*)
fun open_type (Type ("dummy", [])) = true
  | open_type (TFree ("'_dummy_", _)) = true
  | open_type T = Type_Infer.is_paramT T;

(*3.3.1: a variable's declared type*)
fun declared ctxt (Free (x, T)) =
      (case Proof_Context.def_type ctxt (x, ~1) of
        SOME U => if U = dummyT then NONE else SOME U
      | NONE => if open_type T then NONE else SOME T)
  | declared ctxt (Var (xi, T)) =
      (case Proof_Context.def_type ctxt xi of
        SOME (Type ("_polymorphic_", [U])) => SOME U
      | SOME U => if U = dummyT then NONE else SOME U
      | NONE => if open_type T then NONE else SOME T)
  | declared _ _ = NONE;

(*3.3.2: the type of a head known without inference; bs: the enclosing binders, innermost first,
  each as (its slot, its known type).  The type variables of a constant's or a term binding's
  scheme become inference parameters, which the clause may assign*)
fun head_type ctxt (bs: (typ * typ) list) h =
  (case strip_pos h of
    c $ _ => written c
  | Const (c, _) => Option.map Type_Infer.paramify_vars (Type_Infer_Context.const_type ctxt c)
  | t as Free _ => declared ctxt t
  | t as Var (xi, _) =>
      (case Proof_Context.def_type ctxt xi of
        SOME (Type ("_polymorphic_", [U])) => SOME (Type_Infer.paramify_vars U)
      | _ => declared ctxt t)
  | Bound i =>
      (case try (nth bs) i of
        SOME (slot, _) => if slot = dummyT then NONE else SOME slot
      | NONE => NONE)
  | Abs (_, T, _) => if T = dummyT then NONE else SOME (T --> dummyT)
  | _ => NONE);


(* requirement (a) of SPEC_v4 3.8 *)

(*of a constant: the concept asked at each argument position, and the class of its result after
  n arguments (Res: its owner, possibly none; Alone: the clause decides)*)
datatype result_class = Res of string option | Alone;

fun constant_info ctxt c =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun result (Type ("dummy", [])) = Alone
      | result (U as Type _) = Res (owner_of thy U)
      | result (TFree _) = Res NONE
      | result _ = Alone;
    (*a constant's type is stored certified: its abbreviations are expanded*)
    fun info (U as Type ("fun", [A, B])) =
          let val (asks, results) = info B
          in (owner_of thy A :: asks, result U :: results) end
      | info U = ([], [result U]);
  in Option.map info (Type_Infer_Context.const_type ctxt c) end;

(*computed once in a run of the step: the run's context holds the cache*)
structure Constant_Info = Proof_Data
(
  type T = (string -> (string option list * result_class list) option) option;
  fun init _ = NONE;
);

fun run_context ctxt =
  Constant_Info.put (SOME (Symtab.apply_unsynchronized_cache (constant_info ctxt))) ctxt;

fun const_info ctxt c =
  (case Constant_Info.get ctxt of
    SOME info => info c
  | NONE => constant_info ctxt c);


(* the concept asked, the table of the variables' concepts *)

(*D 5.10: the type asked at argument i of the head h, by the head's own type (3.3.2), outside any
  binder: a bound variable has none, whatever its binder writes.  A constant's type is stored
  certified.*)
fun asked_type ctxt h i =
  (case strip_pos h of
    Const (c, _) =>
      Type_Infer_Context.const_type ctxt c
      |> Option.mapPartial (fn T => try (nth (binder_types T)) i)
  | _ => Option.mapPartial (nth_domain ctxt i) (head_type ctxt [] h));

(*asked: the concept asked at argument i of the head h*)
fun asked ctxt bs h i =
  (case strip_pos h of
    Const (c, _) =>
      (case const_info ctxt c of
        SOME (asks, _) => if i < length asks then nth asks i else NONE
      | NONE => NONE)
  | _ =>
      Option.mapPartial (owner ctxt)
        (Option.mapPartial (nth_domain ctxt i) (head_type ctxt bs h)));

(*paths from a member's root, reversed: 0 function, 1 argument, 2 body; those of argument i of n
  and of the head of an application of n arguments, from the application's*)
fun arg_rpath n i = cons 1 o funpow (n - 1 - i) (cons 0);
fun head_rpath n = funpow n (cons 0);

(*a node of the batch: its member and its reversed path (site)*)
structure Pathtab = Table(type key = int * int list val ord = prod_ord int_ord (list_ord int_ord));

(*the asks at the direct occurrences in the member m of the batch: add nodes u d for an
  occurrence u (position constraints stripped) at which d is asked, nodes those of its enclosing
  binders, innermost first; binder node T at each binder, of slot T; requirement (b): one walk
  serves every variable and every binder (SPEC_v4 3.8)*)
fun fold_asks ctxt binder add m t0 acc0 =
  let
    fun walk nodes bs rp t acc =
      (case t of
        Abs (_, T, b) =>
          walk ((m, rp) :: nodes) ((T, dummyT) :: bs) (2 :: rp) b (binder (m, rp) T acc)
      | c $ u =>
          if is_pos c then walk nodes bs (1 :: rp) u acc
          else
            (case written c of
              SOME T =>
                walk nodes bs (1 :: rp) u
                  (case owner ctxt T of SOME d => add nodes (strip_pos u) d acc | NONE => acc)
            | NONE =>
                let
                  val (h, args) = spine t;
                  val n = length args;
                  fun ask (i, a) =
                    (case asked ctxt bs h i of SOME d => add nodes (strip_pos a) d | NONE => I);
                  fun arg (i, a) = walk nodes bs (arg_rpath n i rp) a;
                in
                  acc
                  |> fold_index ask args
                  |> walk nodes bs (head_rpath n rp) h
                  |> fold_index arg args
                end)
      | _ => acc);
  in walk [] [] [] t0 acc0 end;

(*3.3.3: the table of the variables' concepts, free and schematic variables of the batch, a
  variable at the type of the first occurrence that has one, as each occurrence constrains it
  (Type_Infer_Context.prepare); with the asks at the bound variable of each binder of dummy slot,
  by its node (3.3.4)*)
fun table ctxt ts =
  let
    val thy = Proof_Context.theory_of ctxt;
    val types =
      fold (Term.fold_aterms (fn t =>
        (case atom_key t of
          SOME k =>
            Symtab.map_default (k, NONE) (fn NONE => declared ctxt t | _ => raise Symtab.SAME)
        | NONE => I))) ts Symtab.empty;
    fun binder node T = T = dummyT ? apsnd (Pathtab.update (node, []));
    fun add nodes u d (asks, binders) =
      (case (atom_key u, u) of
        (SOME k, _) => (Symtab.cons_list (k, d) asks, binders)
      | (NONE, Bound j) =>
          (asks,
            (case try (nth nodes) j of
              SOME node => Pathtab.map_entry node (cons d) binders
            | NONE => binders))
      | _ => (asks, binders));
    val (asks, binders) =
      fold_index (fn (m, t) => fold_asks ctxt binder add m t) ts (Symtab.empty, Pathtab.empty);
    fun own (_, SOME T) = owner ctxt T
      | own (k, NONE) = most_specific thy (Symtab.lookup_list asks k);
    val variables =
      Symtab.fold (fn kT => (case own kT of SOME d => Symtab.update (fst kT, d) | NONE => I))
        types Symtab.empty;
  in (variables, binders) end;

(*3.3.4: a bound variable's known type: its slot, else the concept type of its most specific
  ask within its body, by the binder's node*)
fun bound_known ctxt binders node T =
  if T <> dummyT then T
  else
    let val thy = Proof_Context.theory_of ctxt in
      (case most_specific thy (the (Pathtab.lookup binders node)) of
        SOME d => concept_type thy d
      | NONE => dummyT)
    end;



(** 3.3.6: plain type inference of the argument alone, on the argument as stage 0 prepares it **)

(*the occurrences of each inference parameter in the types of ts*)
fun param_counts ts =
  fold (Term.fold_types (Term.fold_atyps
    (fn TVar (xi, _) =>
        if Type_Infer.is_param xi then Vartab.map_default (xi, 0) (fn n => n + 1) else I
      | _ => I))) ts Vartab.empty;

fun add_params T =
  fold (fn (xi, _) => if Type_Infer.is_param xi then insert (op =) xi else I)
    (Term.add_tvarsT T []);

(*the run's batch as stage 0 prepares it, once per run.  Before the run's first call of the
  clause: the views the run has inserted so far (member, path, views innermost first), newest
  first.  From that call on: the prepared batch (its next parameter index, its members, the
  occurrences of its parameters but in members TYPE(T)), with every view the run inserts put
  over the same node, typed dummy; NONE if prepare fails*)
datatype prepared =
  Pending of (int * int list * string list) list
| Ready of (int * term list * int Vartab.table) option;

(*where the step stands: the batch after A0, the member, the path from the member's root,
  reversed (0 function, 1 argument, 2 body), the run's prepared batch*)
type site =
  {batch: term list, member: int, rpath: int list, prepared: prepared Unsynchronized.ref};

fun map_rpath f ({batch, member, rpath, prepared}: site) : site =
  {batch = batch, member = member, rpath = f rpath, prepared = prepared};

fun down d = map_rpath (cons d);

(*the roots of one run of the step on a batch, one per member*)
fun sites batch : site list =
  let val prepared = Unsynchronized.ref (Pending [])
  in
    map_index (fn (m, _) => {batch = batch, member = m, rpath = [], prepared = prepared}) batch
  end;

fun map_at [] f t = f t
  | map_at (0 :: p) f (t $ u) = map_at p f t $ u
  | map_at (1 :: p) f (t $ u) = t $ map_at p f u
  | map_at (2 :: p) f (Abs (x, T, b)) = Abs (x, T, map_at p f b)
  | map_at _ _ t = raise TERM ("map_at", [t]);

(*the views vs (innermost first) over a, as the step inserts them*)
fun wrap vs a = fold (fn v => fn t => Const (v, dummyT) $ t) vs a;

(*views the run inserts go into its prepared batch too, over the same node: a path of the batch
  leads to the same node in its preparation, and the run inserts below a node before it inserts
  over it*)
fun put_views (site: site) vs =
  let val (r, m, p) = (#prepared site, #member site, rev (#rpath site)) in
    (case ! r of
      Pending l => r := Pending ((m, p, vs) :: l)
    | Ready (SOME (idx, pb, counts)) =>
        r := Ready (SOME (idx, nth_map m (map_at p (wrap vs)) pb, counts))
    | Ready NONE => ())
  end;

(*prepare keeps every application and abstraction and wraps only atoms in constraints, so a
  path leads to the same node in the prepared member; the slots on the way, innermost first*)
fun follow [] t slots = (t, slots)
  | follow (0 :: p) (t $ _) slots = follow p t slots
  | follow (1 :: p) (_ $ u) slots = follow p u slots
  | follow (2 :: p) (Abs (_, T, b)) slots = follow p b (T :: slots)
  | follow _ t _ = raise TERM ("follow", [t]);

(*the term and its preparation side by side*)
fun strip_pos2 (t as c $ u, t' as _ $ u') = if is_pos c then strip_pos2 (u, u') else (t, t')
  | strip_pos2 tt = tt;

fun spine2 tt =
  let
    fun go (tt as (c $ u, c' $ u')) args =
          if is_pos c orelse is_some (written c) then (tt, args) else go (c, c') ((u, u') :: args)
      | go tt args = (tt, args);
  in go (strip_pos2 tt) [] end;

fun fold_atoms2 f (Abs (_, _, b), Abs (_, _, b')) acc = fold_atoms2 f (b, b') acc
  | fold_atoms2 f (t $ u, t' $ u') acc = fold_atoms2 f (u, u') (fold_atoms2 f (t, t') acc)
  | fold_atoms2 f tt acc = f tt acc;

(*a prepared atom: the constraints stage 0 puts around it (pre-term type outside, declared type
  inside)*)
fun innermost (Const ("_type_constraint_", Type ("fun", [T, _])) $ u) =
      (case innermost u of NONE => SOME T | some => some)
  | innermost _ = NONE;

fun core (_ $ u) = core u
  | core t = t;

fun retype K (c $ u) = c $ retype K u
  | retype K (Free (x, _)) = Free (x, K)
  | retype K (Var (xi, _)) = Var (xi, K)
  | retype K (Const (c, _)) = Const (c, K)
  | retype _ t = t;

(*a batch as stage 0 prepares it, under the clause's context, with the occurrences of its
  parameters but in members TYPE(T), which state no equation about T; NONE if prepare fails*)
fun prepare_batch ctxt batch =
  try (Type_Infer_Context.prepare (Config.put show_concepts true ctxt)) batch
  |> Option.map (fn (idx, pb) =>
    (idx, pb,
     param_counts
      (map_filter (fn (t, t') => if can Logic.dest_type t then NONE else SOME t') (batch ~~ pb))));

(*the run's prepared batch, prepared at its first use with the views inserted so far put in*)
fun prepared_batch ctxt (site: site) =
  (case ! (#prepared site) of
    Ready p => p
  | Pending l =>
      let
        val p =
          prepare_batch ctxt (#batch site)
          |> Option.map (fn (idx, pb, counts) =>
            (idx, fold_rev (fn (m, path, vs) => nth_map m (map_at path (wrap vs))) l pb, counts));
      in #prepared site := Ready p; p end);

(*steps 1 to 4: the copy of the argument a at the site, read off a prepared batch in which the
  views inserted below a stand over their nodes*)
fun clause_copy ctxt env (site: site) (bs: (typ * typ) list) a (idx, pbatch, counts) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val (a', slots) = follow (rev (#rpath site)) (nth pbatch (#member site)) [];
    val next = Unsynchronized.ref idx;
    fun new_param () = Type_Infer.mk_param (! next) [] before next := ! next + 1;

    (*shared: occurs in the prepared batch outside the argument*)
    val inside = param_counts [a'];
    fun cnt tab xi = the_default 0 (Vartab.lookup tab xi);
    fun outside xi = cnt counts xi > cnt inside xi;

    (*names that outlive the batch: a variable (not a term binding with a polymorphic type, which
      stage 0 instantiates afresh) at its known type: the type stage 0 attaches nearest to it, else
      the concept type of its table entry, else a parameter; every parameter of it held*)
    fun binding (Var (xi, _)) =
          (case Proof_Context.def_type ctxt xi of
            SOME (Type ("_polymorphic_", _)) => true
          | _ => false)
      | binding _ = false;
    fun known_of t t' =
      (case innermost t' of
        SOME K => K
      | NONE =>
          (case Option.mapPartial (Symtab.lookup env) (atom_key t) of
            SOME d =>
              (case concept_type thy d of
                Type (c, Ts) => Type (c, map (fn _ => new_param ()) Ts)
              | _ => new_param ())
          | NONE => new_param ()));
    val (memo, vparams) =
      fold_atoms2 (fn (t, t') => fn (tab, vps) =>
        (case atom_key t of
          SOME k =>
            if binding t then (tab, vps)
            else
              ((if AList.defined (op =) tab k then tab else (k, known_of t t') :: tab),
               (case core t' of
                 Free (_, TVar (xi, _)) => insert (op =) xi vps
               | Var (_, TVar (xi, _)) => insert (op =) xi vps
               | _ => vps))
        | NONE => (tab, vps))) (a, a') ([], []);
    val named = Unsynchronized.ref (fold (fn (_, K) => add_params K) memo []);
    fun new_held () = let val T = new_param () in named := add_params T (! named); T end;
    fun shared xi = outside xi orelse member (op =) (! named) xi;
    (*a variable's own parameter is replaced by its known type in the copy*)
    fun held xi = shared xi orelse member (op =) vparams xi;

    (*a place: its type holds nothing the inference may assign, and it shares no live name with
      the rest of the argument*)
    fun fixed_type T = not (Term.exists_subtype open_type T);
    fun no_inner lev t = not (exists (fn j => j < lev) (loose_bnos t));
    fun no_live_link u' =
      let val here = param_counts [u']
      in Vartab.forall (fn (xi, n) => held xi orelse n = cnt inside xi) here end;
    fun place lev T (u, u') =
      fixed_type (expand ctxt T) andalso no_inner lev u andalso no_live_link u';

    (*the copy: the prepared argument; places as dummy patterns; each variable at its known type*)
    fun var_copy t t' =
      (case Option.mapPartial (AList.lookup (op =) memo) (atom_key t) of
        SOME K => retype K t'
      | NONE => t');
    fun cp lev ibs (tt as (t, t')) =
      (case tt of
        (Abs (x, T, b), Abs (_, T', b')) => Abs (x, T', cp (lev + 1) ((T, dummyT) :: ibs) (b, b'))
      | (c $ u, c' $ u') =>
          if is_pos c then c' $ cp lev ibs (u, u')
          else
            (case written c of
              SOME T =>
                if place lev T (u, u') then Term.dummy_pattern (expand ctxt T)
                else c' $ cp lev ibs (u, u')
            | NONE =>
                let
                  val ((h, h'), args) = spine2 tt;
                  val hT = head_type ctxt ibs h;
                  fun arg (i, xx) =
                    (case Option.mapPartial (nth_domain ctxt i) hT of
                      SOME D =>
                        if place lev D xx then Term.dummy_pattern (expand ctxt D)
                        else cp lev ibs xx
                    | NONE => cp lev ibs xx);
                  val h'' = cp lev ibs (h, h');
                  val args' = map_index arg args;
                in list_comb (h'', args') end)
      | (Free _, _) => var_copy t t'
      | (Var _, _) => if binding t then t' else var_copy t t'
      (*a constant's instance is fresh in this preparation and in infer_types' own*)
      | (Const _, _) => retype dummyT t'
      | _ => t');
    val c0 =
      (case (a, a') of
        (c $ u, c' $ u') => if is_some (written c) then c' $ cp 0 bs (u, u') else cp 0 bs (a, a')
      | _ => cp 0 bs (a, a'));

    (*closed over the enclosing binders, innermost first: the prepared slot; a dummy slot whose
      bound variable has a concept by the rule, at that concept's type with held parameters*)
    val closed =
      fold2 (fn (T, known) => fn T' => fn t =>
        let
          val K =
            if T = dummyT andalso known <> dummyT then
              (case known of Type (c, Ts) => Type (c, map (fn _ => new_held ()) Ts) | _ => T')
            else T';
        in Abs ("x", K, t) end) bs slots c0;

    (*each shared parameter a fixed type variable of its own, invented after declaring the copy*)
    val defS = Sign.defaultS thy;
    val fixed =
      filter (fn (xi, _) => Type_Infer.is_param xi andalso shared xi) (Term.add_tvars closed []);
    val sorts = map (fn (_, S) => if null S then defS else S) fixed;
    val vs = #1 (Variable.invent_types sorts (Variable.declare_names closed ctxt));
    val tab = map fst fixed ~~ map TFree vs;
  in
    Term.map_types (Term.map_atyps (fn T as TVar (xi, _) =>
      (case AList.lookup (op =) tab xi of SOME U => U | NONE => T) | T => T)) closed
  end;

(*steps 5 and 6: an error message that the inference builds and discards does not run the hiding*)
fun clause_answer ctxt bs copy =
  (case try (Type_Infer_Context.infer_types (Config.put show_concepts true ctxt)) [copy] of
    SOME [t] =>
      (case range_after ctxt (length bs) (Term.fastype_of t) of
        SOME (U as Type _) => owner ctxt U
      | _ => NONE)
  | _ => NONE);

fun alone ctxt env site bs a =
  (case prepared_batch ctxt site of
    NONE => NONE
  | SOME p => clause_answer ctxt bs (clause_copy ctxt env site bs a p));


(* 3.3.5: the concept of an argument *)

(*zone D's trigger: its payload, the first argument, is opaque at printing*)
fun is_trigger (Const (c, _)) = c = \<^const_name>\<open>Pure.concept_notation\<close>
  | is_trigger _ = false;

(*clause: the answer where only the clause decides.  A trigger shape, which the hiding meets, and
  a "_" have no concept, the only answer that inference could give (D 8.5)*)
fun concept_by clause ctxt env bs a =
  let
    val (h, args) = spine a;
    val n = length args;
    fun from_type T =
      (case Option.map (expand ctxt) (range_after ctxt n T) of
        SOME (U as Type (c, _)) => if c = "dummy" then clause () else owner ctxt U
      | SOME (TFree _) => NONE
      | _ => clause ());
    fun var t =
      if n = 0 then Symtab.lookup env (the (atom_key t))
      else (case declared ctxt t of SOME T => from_type T | NONE => clause ());
  in
    (case strip_pos h of
      Bound i =>
        (case try (nth bs) i of
          SOME (slot, known) =>
            if n = 0 then owner ctxt known
            else if slot = dummyT then clause () else from_type slot
        | NONE => NONE)
    | c $ _ => (case written c of SOME T => from_type T | NONE => clause ())
    | h' as Const (c, _) =>
        if is_trigger h' orelse n = 0 andalso Term.is_dummy_pattern h' then NONE
        else
          (case const_info ctxt c of
            SOME (_, results) =>
              (case try (nth results) n of
                SOME (Res r) => r
              | _ => clause ())
          | NONE => NONE)
    | t as Free _ => var t
    | t as Var _ => var t
    | _ => clause ())
  end;

fun concept_of ctxt env site bs a = concept_by (fn () => alone ctxt env site bs a) ctxt env bs a;



(** A4: the insertion pass (SPEC_v4 3.4) **)

fun fix_arg ctxt env site bs want a =
  (case want of
    NONE => a
  | SOME c =>
      (case concept_of ctxt env site bs a of
        SOME d =>
          if d = c then a
          else
            (case chain (Proof_Context.theory_of ctxt) d c of
              SOME vs => (put_views site vs; wrap vs a)
            | NONE => a)
      | NONE => a));

fun ins ctxt env binders (site: site) bs t =
  (case t of
    Abs (x, T, b) =>
      let val known = bound_known ctxt binders (#member site, #rpath site) T
      in Abs (x, T, ins ctxt env binders (down 2 site) ((T, known) :: bs) b) end
  | c $ u =>
      if is_pos c then c $ ins ctxt env binders (down 1 site) bs u
      else
        (case written c of
          SOME T =>
            c $ fix_arg ctxt env (down 1 site) bs (owner ctxt T)
              (ins ctxt env binders (down 1 site) bs u)
        | NONE =>
            let
              val (h, args) = spine t;
              val n = length args;
              fun at i = map_rpath (arg_rpath n i) site;
              (*a trigger's payload is opaque (hidden_all, hide)*)
              fun arg (i, a) =
                if i = 0 andalso is_trigger h then a
                else
                  fix_arg ctxt env (at i) bs (asked ctxt bs h i)
                    (ins ctxt env binders (at i) bs a);
            in
              list_comb (ins ctxt env binders (map_rpath (head_rpath n) site) bs h,
                map_index arg args)
            end)
  | _ => t);

fun insertion_pass run ts =
  let val (env, binders) = table run ts
  in map2 (fn site => ins run env binders site []) (sites ts) ts end;



(** the step at stage -200 **)

(*SPEC_v4 3.8, the early exit at reading: no head's own type and no written type of the batch
  mentions a concept type, so no position asks a concept and A0 has nothing to copy.  Each
  constant's own type is tested once; the TYPE terms of the positions, which the check gets after
  the batch (Syntax_Phases.check_terms), carry type parameters, or the type of a placeholder
  after some of its arguments.*)
fun needs_step ctxt ts =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun carried T = T <> dummyT andalso not (Type_Infer.is_paramT T) andalso mentions ctxt T;
    val const_type = Type_Infer_Context.const_type ctxt;
    fun const_hit c =
      c <> "_type_constraint_" andalso
        (case const_type c of SOME T => raw_mentions thy T | NONE => false);
    fun var_hit t = (case declared ctxt t of SOME T => raw_mentions thy T | NONE => false);
    fun walk (Const ("_type_constraint_", Type ("fun", [T, _]))) =
          not (is_pos_type T) andalso mentions ctxt T
      | walk (Const (\<^const_name>\<open>Pure.type\<close>, Type (\<^type_name>\<open>itself\<close>, [T]))) = carried T
      | walk (Const (_, T)) = carried T
      | walk (t as Free _) = var_hit t
      | walk (t as Var _) = var_hit t
      | walk (Abs (_, T, b)) = carried T orelse walk b
      | walk (t $ u) = walk t orelse walk u
      | walk _ = false;
  in exists const_hit (fold Term.add_const_names ts []) orelse exists walk ts end;

(*whether the step runs on the batch*)
fun runs ctxt ts = Config.get ctxt enabled andalso needs_step ctxt ts;

(*A0: the types written on binders copied into their slots, before zone D's reading*)
fun copy_written_types ctxt ts = if runs ctxt ts then copy_binder_types ctxt ts else ts;

(*A4: the views inserted, after zone D's reading, by the concepts of the variables in the batch
  as zone D left it*)
fun insert_views ctxt ts = if runs ctxt ts then insertion_pass (run_context ctxt) ts else ts;

(*The step around zone D's reading of the batch (SPEC_v4 3.4): A0, the reading, A4.  Where the
  reading leaves the batch as it is (NONE), whether the step runs is asked once.*)
fun around ctxt read ts =
  let
    val step = runs ctxt ts;
    val ts0 = if step then copy_binder_types ctxt ts else ts;
  in
    (case read ts0 of
      NONE => (if step then insertion_pass (run_context ctxt) ts0 else ts0, ctxt)
    | SOME (ts1, ctxt') => (insert_views ctxt ts1, ctxt'))
  end;



(** the hiding at printing (SPEC_v4 3.5) **)

fun erase t = Term.map_types (K dummyT) t;

(*the head as the printed text shows it*)
fun print_asked ctxt h i = asked ctxt [] (erase h) i;

(*D 5.10, 8.1: the type that reading the printed text asks at argument i of the head h, no opened
  bound variable: a constant's own type; a variable's type, which 8.1 assumes known; that of an
  abstraction printed as one, only where its bound variable is printed with its type, at its
  first argument (head_type); none at a bound variable*)
fun print_asked_type ctxt h i =
  (case h of
    Const _ => asked_type ctxt h i
  | Free (_, T) => nth_domain ctxt i T
  | Var (_, T) => nth_domain ctxt i T
  | Abs (_, T, _) =>
      if i = 0 andalso (Config.get ctxt show_types orelse Config.get ctxt show_sorts)
      then SOME T else NONE
  | _ => NONE);

(*P0: the printed text with every candidate stack hidden whole, types erased*)
fun hidden_all ctxt t =
  (case t of
    Abs (x, _, b) => Abs (x, dummyT, hidden_all ctxt b)
  | _ $ _ =>
      let
        val thy = Proof_Context.theory_of ctxt;
        val (h, args) = strip_comb t;
        val h' = (case h of Abs _ => hidden_all ctxt h | _ => erase h);
        fun arg (i, a) =
          if i = 0 andalso is_trigger h then erase a
          else
            (case (print_asked ctxt h i, Concept_Type.strip_major_views thy a) of
              (SOME _, (_ :: _, b)) => hidden_all ctxt b
            | _ => hidden_all ctxt a);
      in list_comb (h', map_index arg args) end
  | _ => erase t);

(*D's design P1.1 (一): on the printed text p (a thunk), every candidate stack hidden, the step
  finds for the structure term K a concept of K's own type, so that reading puts back the views
  over K.  As the step judges an argument (3.3.5) but without the clause: a variable by its
  declared type, else by the asks on p*)
fun printing_known ctxt p =
  let
    val run = run_context ctxt;
    val env = Lazy.lazy (fn () => #1 (table run [hidden_all run (p ())]));
    fun found t =
      (case atom_key t of
        SOME k =>
          (case declared run t of
            SOME T => owner run T
          | NONE => Symtab.lookup (Lazy.force env) k)
      | NONE => concept_by (fn () => NONE) run Symtab.empty [] t);
  in
    fn K =>
      (case found (erase K) of
        SOME d => owner run (fastype_of K) = SOME d
      | NONE => false)
  end;

fun hidden v b = Const (\<^const_name>\<open>hidden_view\<close>, fastype_of v --> fastype_of v) $ v $ b;

(*the views over b, the one applied first at the head first: all hidden where P1 restores them,
  else all but that one*)
fun rebuild restored (v :: vs) b = fold hidden vs (if restored then hidden v b else v $ b)
  | rebuild _ [] b = b;

(*the step run once on P0; a stack is restored where P1 carries the same views*)
fun hide ctxt t0 =
  let val thy = Proof_Context.theory_of ctxt in
    if Config.get ctxt show_concepts orelse
      not (Term.exists_Const (fn (c, _) => is_view thy c) t0) orelse
      Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>hidden_view\<close>) t0
    then t0
    else
      let
        val run = run_context ctxt;
        val p0 = hidden_all run t0;
        val p1 = the_single (insertion_pass run [p0]);
        fun tr t p =
          (case (t, p) of
            (Abs (x, T, b), Abs (_, _, pb)) => Abs (x, T, tr b pb)
          | (_ $ _, _ $ _) =>
              let
                val (h, args) = strip_comb t;
                val (ph, pargs) = strip_comb p;
                val h' = (case (h, ph) of (Abs _, Abs _) => tr h ph | _ => h);
                fun arg ((i, a), pa) =
                  if i = 0 andalso is_trigger h then a
                  else
                    (case (print_asked run h i, Concept_Type.strip_major_views thy a) of
                      (SOME _, (vs as _ :: _, b)) =>
                        let
                          val (ws, pb) = Concept_Type.strip_major_views thy pa;
                          val restored = map dest_Const_name ws = map dest_Const_name vs;
                        in rebuild restored vs (tr b pb) end
                    (*views that P1 put over an argument that carries none in t (only on an
                      ill-typed term, as an error message prints one) are walked past*)
                    | (_, ([], _)) => tr a (Concept_Type.below_major_views thy pa)
                    | _ => tr a pa);
              in
                if length args <> length pargs then t
                else list_comb (h', map arg (map_index I args ~~ pargs))
              end
          | _ => t);
      in tr t0 p1 end
  end;

end;
