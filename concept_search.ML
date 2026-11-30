(*  Title:      concept_search.ML

The search of concept_fact.

The kernel knows goals only by what a problem tells of them: the key of a goal as it is solved,
and the steps that apply to it.  A step is a rule on the goal: a premise of it is a goal again, at
the distance of the goal or a leap further, or a condition that is left to the user.  The
effective distance of a solution adds, for every step that leaves conditions, the distance of its
goal and its leap.  The search takes the solutions of least effective distance: the first one
found where that is 0, else all of them, as far as the number of solutions allows and until they
leave no condition as conditions are given to the user; the solutions of one goal are
alternatives.

Branches are taken from a queue by effective distance, then by the number of steps that leave
conditions, then by the number of steps, then by age.  A table has every goal at its distance:
being solved, with the branches that wait for it, or solved, with its first solution and the
solutions recorded after it that tie with it.  A goal solved without conditions serves at every
distance.

A premise may stand under a wrapper: parameters and hypotheses around its goal.  The key is the
problem's: it may make goals of one form under different hypotheses different goals.  What a
solution leaves stands under the wrapper.

What a problem tells of a goal, makes of its steps or makes of a condition may take a search of
its own: the kernel tells it the situation, for that search to go on from.  The key of a goal is
asked for when a branch takes the goal up, and the branch may have to wait for a goal under way
on it.  The steps of a goal are made once, where it is entered at its distance, for every branch
that comes to it there.
*)

signature CONCEPT_SEARCH_KERNEL =
sig
  datatype ('a, 'c) premise = Subgoal of 'a | Condition of 'c
  type ('g, 'r, 'c) step =
   {rule: 'r, premises: ('g * bool, 'c) premise list, leap: int}
  type ('g, 'w, 's) reading =
   {wrapper: 'g -> 'w option, trivial: 's -> bool, same: 's * 's -> bool,
    same_wrapper: 'w * 'w -> bool}
  datatype ('g, 'r, 's) derivation =
    Derivation of
     {goal: 'g,
      solutions: {rule: 'r, premises: (('g, 'r, 's) derivation, 's) premise list} list}
  type ('g, 'r, 's) solution =
   {rule: 'r, premises: (('g, 'r, 's) derivation, 's) premise list}
  type 'g situation =
   {dist: int, steps: int, under_way: ('g * (int * int)) list}
  exception STOP
  exception WAIT of int * int
  exception ASIDE
  type ('g, 'w, 'r, 'c, 's) problem =
   {key: 'g situation -> 'g -> int, steps: 'g situation -> 'g -> ('g, 'r, 'c) step list,
    solved: 'g -> (unit -> ('g, 'r, 's) solution list) -> unit,
    simplify: 'g situation -> 'c -> 's, as_written: 'c -> 's,
    reading: ('g, 'w, 's) reading}
  type limits =
   {max_search_distance: int, max_leaps: int, max_solution_number: int, unconditional: bool}
  datatype ('w, 's) literal =
      Cond of 's
    | Or of ('w, 's) literal list list
    | Under of 'w * ('w, 's) literal
  val count: ('w, 's) literal list -> int
  val conditions: ('g, 'w, 's) reading -> ('g, 'r, 's) derivation -> ('w, 's) literal list
  datatype failure = No_Plan | Stopped
  datatype ('g, 'w, 'r, 's) result =
      Found of
       {derivation: ('g, 'r, 's) derivation, conditions: ('w, 's) literal list, distance: int,
        count: int, cut_short: bool}
    | Failed of failure
  val search: ('g, 'w, 'r, 'c, 's) problem -> limits -> {goal: 'g, dist: int, steps: int} ->
    ('g, 'w, 'r, 's) result
end;

structure Concept_Search_Kernel: CONCEPT_SEARCH_KERNEL =
struct

(** problems **)

(*a premise of a rule: a goal again, or a condition that the rule leaves*)
datatype ('a, 'c) premise = Subgoal of 'a | Condition of 'c;

fun map_premise f _ (Subgoal a) = Subgoal (f a)
  | map_premise _ g (Condition c) = Condition (g c);

(*a rule on a goal.  premises: in their order, a goal with whether it stays at the distance of
  the goal of the rule, or a condition, which may have been read already*)
type ('g, 'r, 'c) step = {rule: 'r, premises: ('g * bool, 'c) premise list, leap: int};

(*how the conditions that a derivation leaves are read.  wrapper: the one under which a goal
  stands as a premise; trivial: a condition that holds as it stands; same: two conditions that
  say the same; a condition says the same wherever it stands, under a wrapper or not*)
type ('g, 'w, 's) reading =
 {wrapper: 'g -> 'w option, trivial: 's -> bool, same: 's * 's -> bool,
  same_wrapper: 'w * 'w -> bool};

(*what a search finds of a goal: its solutions, alternatives of one another, each a rule with
  what was found of its goals and with its conditions*)
datatype ('g, 'r, 's) derivation =
  Derivation of
   {goal: 'g,
    solutions: {rule: 'r, premises: (('g, 'r, 's) derivation, 's) premise list} list};

type ('g, 'r, 's) solution = {rule: 'r, premises: (('g, 'r, 's) derivation, 's) premise list};

(*where the search stands when it asks for the key of a goal, for the steps of a goal, or for a
  condition as it is given to the user.  dist, steps: of that goal, or of the goal whose
  solution leaves the condition; under_way: goals that are being solved, each with its entry:
  for a key, those on the branch of the goal; for steps, the goal alone, under way on every
  branch while they are made; for a condition, none*)
type 'g situation =
 {dist: int, steps: int, under_way: ('g * (int * int)) list};

(*what the functions of a problem may raise.  STOP: the search ends with what it has; WAIT, from
  key only: the goal cannot be told before the entry is solved, which is one of under_way; ASIDE,
  from key only: the goal cannot be told in this search, and the branch is left aside*)
exception STOP;
exception WAIT of int * int;
exception ASIDE;

(*key: goals of one key are one goal to the table; steps: of a goal entered at its distance, in
  the order in which they are tried; solved: called when a goal is first solved without
  conditions, with what gives its solutions then and later;
  simplify: of a condition as a rule leaves it, the condition as it is given to the user;
  as_written: the same without any work.  key, steps and simplify are told the situation.  A
  step leaves a condition where it has one that does not hold as written*)
type ('g, 'w, 'r, 'c, 's) problem =
 {key: 'g situation -> 'g -> int, steps: 'g situation -> 'g -> ('g, 'r, 'c) step list,
  solved: 'g -> (unit -> ('g, 'r, 's) solution list) -> unit,
  simplify: 'g situation -> 'c -> 's, as_written: 'c -> 's,
  reading: ('g, 'w, 's) reading};

(*max_search_distance: no step with premises on a goal whose distance and number of steps add
  up to it; max_leaps: no branch of this effective distance; max_solution_number: of the
  solutions of the result, as its conditions show them; unconditional: no step that leaves
  conditions*)
type limits =
 {max_search_distance: int, max_leaps: int, max_solution_number: int, unconditional: bool};



(** conditions **)

(*A conjunction is a list of literals, none twice; the empty one is true.  A disjunction has
  two branches or more, each a conjunction.  Under: a literal under a wrapper; a conjunction
  under a wrapper is its literals, each under the wrapper*)
datatype ('w, 's) literal =
    Cond of 's
  | Or of ('w, 's) literal list list
  | Under of 'w * ('w, 's) literal;

fun same_literal ({same, same_wrapper, ...}: ('g, 'w, 's) reading) =
  let
    fun eq (Cond a, Cond b) = same (a, b)
      | eq (Or bs, Or cs) = eq_set (eq_set eq) (bs, cs)
      | eq (Under (w, a), Under (w', b)) = same_wrapper (w, w') andalso eq (a, b)
      | eq _ = false;
  in eq end;

(*xs, then what ys has more*)
fun join eq xs ys = xs @ subtract eq xs (distinct eq ys);

(*the branches that have no other branch as a part: A or (A and B) is A*)
fun absorb eq conjs =
  conjs |> filter_out (fn b =>
    exists (fn c => subset eq (c, b) andalso not (subset eq (b, c))) conjs);

(*A conjunction and a disjunction made simpler, by steps that keep what they say, until no step
  applies; ctx and outer: the literals that hold around them.  A literal that holds around is
  dropped; under a wrapper, what holds around the wrapper holds, and what holds around it under
  the same wrapper.  A branch with another branch as a part is dropped, so a true branch leaves
  the disjunction true; then a disjunction that is a branch becomes its branches; what all
  branches have is taken out of the disjunction*)
fun clean_conj (reading as {same_wrapper, ...}: ('g, 'w, 's) reading) ctx lits =
  let
    val eq = same_literal reading;
    fun inside w =
      map_filter (fn Under (w', l) => if same_wrapper (w, w') then SOME l else NONE | _ => NONE);
    fun normal lits = subtract eq ctx (distinct eq lits);
    fun pass [] lits changed = (lits, changed)
      | pass (d :: todo) lits changed =
          if member eq lits d then
            let
              val around = join eq ctx (remove eq d lits);
              val replacement =
                (case d of
                  Or branches => clean_or reading around branches
                | Under (w, l) =>
                    map (fn l' => Under (w, l'))
                      (clean_conj reading (join eq around (inside w around)) [l])
                | Cond _ => [d]);
            in
              if eq_set eq (replacement, [d]) then pass todo lits changed
              else
                pass todo (normal (maps (fn l => if eq (l, d) then replacement else [l]) lits))
                  true
            end
          else pass todo lits changed;
    fun loop lits =
      (case pass (filter_out (fn Cond _ => true | _ => false) lits) lits false of
        (lits', true) => loop lits'
      | (lits', false) => lits');
  in loop (normal lits) end
and clean_or reading outer branches =
  let
    val eq = same_literal reading;
    val eq_conj = eq_set eq;
    fun round common bs =
      (case
        map (clean_conj reading (join eq outer common)) bs
        |> distinct eq_conj |> absorb eq
        |> maps (fn [Or inner] => inner | b => [b]) |> distinct eq_conj |> absorb eq
       of
        [b] => join eq common b
      | bs' =>
          let
            val shared = filter (fn l => forall (fn b => member eq b l) bs') (hd bs');
            val common' = join eq common shared;
            val bs'' = map (subtract eq shared) bs';
          in if eq_set eq_conj (bs'', bs) then common' @ [Or bs''] else round common' bs'' end);
  in round [] (distinct eq_conj branches) end;

fun clean reading = clean_conj reading [];

(*the solutions that a conjunction shows: one, and one more for every further branch of a
  disjunction, wherever it stands*)
fun count conj =
  let
    fun further (Cond _) = 0
      | further (Or bs) = length bs - 1 + fold (fold (Integer.add o further)) bs 0
      | further (Under (_, l)) = further l;
  in 1 + fold (Integer.add o further) conj 0 end;

(*what the solutions of a goal leave: each what its premises leave in their order, a goal by
  its own solutions, a condition itself; alternatives of one another; under the wrapper of the
  goal*)
fun leave (reading as {wrapper, trivial, ...}: ('g, 'w, 's) reading) goal sols =
  let
    val eq = same_literal reading;
    fun left (Subgoal conj) = conj
      | left (Condition c) = if trivial c then [] else [Cond c];
    fun solution premises = fold (fn premise => fn conj => join eq conj (left premise)) premises [];
    val conj = (case map solution sols of [conj] => conj | conjs => [Or conjs]);
  in
    (case wrapper goal of SOME w => map (fn l => Under (w, l)) conj | NONE => conj)
  end;



(** the search **)

(*the conditions that a derivation leaves, made simpler*)
fun conditions (reading: ('g, 'w, 's) reading) derivation =
  let
    fun left (Derivation {goal, solutions}) =
      leave reading goal (solutions |> map (fn {premises, ...} =>
        map (map_premise left I) premises));
  in clean reading (left derivation) end;

(*Stopped: STOP ended the search before its first solution*)
datatype failure = No_Plan | Stopped;

(*cut_short: STOP ended the search after its first solution*)
datatype ('g, 'w, 'r, 's) result =
    Found of
     {derivation: ('g, 'r, 's) derivation, conditions: ('w, 's) literal list, distance: int,
      count: int, cut_short: bool}
  | Failed of failure;

(*the key of a goal with its distance*)
structure Keytab = Table(type key = int * int val ord = prod_ord int_ord int_ord);

(*the branches waiting, by effective distance, steps that leave conditions, steps, age*)
structure Queue = Table(type key = int list val ord = dict_ord int_ord);

(*what a branch has to do next: a goal; or the end of the solution of a goal, with the three
  numbers of the branch when it began*)
datatype 'g item =
    Todo of {goal: 'g, dist: int, steps: int}
  | Done of {key: int * int, goal: 'g, eff: int, ncond: int, nrules: int};

(*a step under way on a goal at dist after steps, with its goals closed so far, the latest
  first: each with the entry that closes it*)
type ('g, 'r, 'c) frame =
 {rule: 'r, premises: ('g * bool, 'c) premise list, closed: ('g * (int * int)) list,
  dist: int, steps: int};

(*the three numbers of a branch: its effective distance, its steps that leave conditions, its
  steps; frames: the innermost first*)
type ('g, 'r, 'c) branch =
 {eff: int, ncond: int, nrules: int, items: 'g item list, frames: ('g, 'r, 'c) frame list};

(*a condition of a solution of a goal at dist after steps: as its rule leaves it, and as it
  is given to the user once that has been made*)
type ('c, 's) cell = {raw: 'c, dist: int, steps: int, simplified: 's option Unsynchronized.ref};

(*a solution of a goal: a step with what closes each of its goals*)
type ('g, 'r, 'c, 's) alt =
 {rule: 'r, premises: ('g * (int * int), ('c, 's) cell) premise list};

(*solved: the three numbers of the first solution; alts: the first solution, then the recorded
  ones; waiting: the latest first*)
type ('g, 'r, 'c, 's) entry =
 {solved: (int * int * int) option, alts: ('g, 'r, 'c, 's) alt list,
  waiting: ('g, 'r, 'c) branch list};

(*the search for a top goal of the key top_id*)
fun search_told (problem: ('g, 'w, 'r, 'c, 's) problem) (limits: limits)
    {goal = top, dist = top_dist, steps = top_steps} top_id =
  let
    val {key = key_of, steps = steps_of, solved = on_solved, simplify, as_written, reading} =
      problem;
    val trivial = #trivial reading;
    val {max_search_distance, max_leaps, max_solution_number, unconditional} = limits;
    val top_key = (top_id, top_dist);


    (* the queue *)

    val queue = Unsynchronized.ref (Queue.empty: ('g, 'r, 'c) branch Queue.table);
    val age = Unsynchronized.ref 0;
    fun push (b as {eff, ncond, nrules, ...}: ('g, 'r, 'c) branch) =
      Unsynchronized.change queue
        (Queue.update ([eff, ncond, nrules, Unsynchronized.inc age], b));


    (* the table *)

    val table = Unsynchronized.ref (Keytab.empty: ('g, 'r, 'c, 's) entry Keytab.table);
    (*the goals solved without conditions, each with the entry that solved it first: that entry
      serves the goal at every distance.  Nothing below it leaves a condition, and no tie is
      recorded there: a premise closed by it adds nothing to the conditions and nothing to
      judge*)
    val unconditional_keys = Unsynchronized.ref (Inttab.empty: (int * int) Inttab.table);
    fun the_entry key = the (Keytab.lookup (! table) key);
    fun solved key = is_some (#solved (the_entry key));
    fun map_entry key f = Unsynchronized.change table (Keytab.map_entry key f);
    fun wait key b =
      map_entry key (fn {solved, alts, waiting} =>
        {solved = solved, alts = alts, waiting = b :: waiting});
    fun alt_of ({rule, premises, closed, dist, steps}: ('g, 'r, 'c) frame) =
      let
        fun fill (Subgoal _ :: premises) (closing :: closed) =
              Subgoal closing :: fill premises closed
          | fill (Condition c :: premises) closed =
              Condition
               {raw = c, dist = dist, steps = steps, simplified = Unsynchronized.ref NONE} ::
                fill premises closed
          | fill _ _ = [];
      in {rule = rule, premises = fill premises (rev closed)}: ('g, 'r, 'c, 's) alt end;
    fun close closing (({rule, premises, closed, dist, steps}: ('g, 'r, 'c) frame) :: frames) =
          {rule = rule, premises = premises, closed = closing :: closed, dist = dist,
           steps = steps} :: frames
      | close _ [] = [];
    (*the goals that are being solved on a branch that still has these items to do, and are
      solved at no distance: one solved without conditions serves here too*)
    fun under_way items =
      items |> map_filter (fn Done {key, goal, ...} =>
          if solved key orelse Inttab.defined (! unconditional_keys) (#1 key) then NONE
          else SOME (goal, key)
        | Todo _ => NONE);


    (* what solutions make of a goal *)

    fun admitted_at admitted key = the_default [0] (Keytab.lookup admitted key);

    (*what the admitted solutions of an entry make of its goal: node makes it of a goal and of
      its solutions, each a rule with what was made of its goals.  A solution that leads back to
      an entry under way is left out at that place, and so is one with a premise of which
      nothing is left*)
    fun build admitted (node: 'g -> ('r * ('a, ('c, 's) cell) premise list) list -> 'a) =
      let
        val memo = Unsynchronized.ref Keytab.empty;
        fun go key under_way =
          if member (op =) under_way key then (NONE, true)
          else
            (case Keytab.lookup (! memo) key of
              SOME made => (made, false)
            | NONE =>
                let
                  val {alts, ...} = the_entry key;
                  fun premise (Subgoal (g, k)) (SOME made, dep) =
                        let val (sols, dep') = go k (key :: under_way) in
                          (Option.map (fn sols => Subgoal (node g sols) :: made) sols,
                            dep orelse dep')
                        end
                    | premise (Condition c) (SOME made, dep) = (SOME (Condition c :: made), dep)
                    | premise _ none = none;
                  fun alternative i =
                    let val {rule, premises}: ('g, 'r, 'c, 's) alt = nth alts i in
                      fold premise premises (SOME [], false)
                      |>> Option.map (fn made => (rule, rev made))
                    end;
                  val made = map alternative (admitted_at admitted key);
                  val dep = exists #2 made;
                  val sols = (case map_filter #1 made of [] => NONE | sols => SOME sols);
                  val _ =
                    if dep then () else Unsynchronized.change memo (Keytab.update (key, sols));
                in (sols, dep) end);
      in fn key => #1 (go key []) end;

    (*a condition as it is given to the user where that has been made, else as written*)
    fun lenient ({raw, simplified, ...}: ('c, 's) cell) =
      (case ! simplified of SOME s => s | NONE => as_written raw);

    (*solutions as they go into a derivation; read: of a condition*)
    fun solutions read sols : ('g, 'r, 's) solution list =
      sols |> map (fn (rule, premises) =>
        {rule = rule,
         premises = map (map_premise I read) premises});
    fun derivation read goal sols = Derivation {goal = goal, solutions = solutions read sols};

    fun situation dist steps under_way : 'g situation =
      {dist = dist, steps = steps, under_way = under_way};

    (*the solutions of an entry solved without conditions: one, which leaves no condition to
      read*)
    fun unconditional_solutions key () =
      solutions lenient (the (build Keytab.empty (derivation lenient) key));

    (*a condition as it is given to the user: made when it is first read so*)
    fun strict ({raw, dist, steps, simplified}: ('c, 's) cell) =
      (case ! simplified of
        SOME s => s
      | NONE =>
          let val s = simplify (situation dist steps []) raw
          in simplified := SOME s; s end);


    (* the result *)

    (*the solutions admitted to the result, where they are more than the first*)
    val admitted = Unsynchronized.ref Keytab.empty;
    val in_result = Unsynchronized.ref Keytab.empty;
    (*the recorded solutions not yet judged, in the order of recording*)
    val pending = Unsynchronized.ref ([]: ((int * int) * int) list);
    (*the effective distance of the first solution of the top goal*)
    val first = Unsynchronized.ref (NONE: int option);
    (*nothing more is to enter the result*)
    val stopped = Unsynchronized.ref false;

    (*the conditions of the result, and the number of solutions that they show; read: of a
      condition*)
    fun evaluate read admitted =
      let
        fun node goal sols =
          leave reading goal (sols |> map (fn (_, premises) => map (map_premise I read) premises));
        val conj = clean reading (node top (the (build admitted node top_key)));
      in (conj, count conj) end;

    (*the entries that the admitted solutions use*)
    fun reach admitted =
      let
        fun visit key seen =
          if Keytab.defined seen key then seen
          else
            fold (fn i =>
                fold (fn Subgoal (_, k) => visit k | Condition _ => I)
                  (#premises (nth (#alts (the_entry key)) i)))
              (admitted_at admitted key) (Keytab.update (key, ()) seen);
      in visit top_key Keytab.empty end;

    (*These solutions become the result, unless it would then show too many solutions: then
      nothing more enters.  Their conditions are simplified for that; where that stops the
      search, they have not entered.  Nothing more enters either once the result leaves no
      condition: no further solution can ask less*)
    fun admit trial =
      let val (conj, n) = evaluate strict trial in
        if n > max_solution_number then stopped := true
        else
         (admitted := trial; in_result := reach trial;
          if null conj orelse n = max_solution_number then stopped := true else ())
      end;

    (*a recorded solution enters the result*)
    fun judge (key, i) =
      admit (Keytab.update (key, admitted_at (! admitted) key @ [i]) (! admitted));

    (*the recorded solutions of the entries in the result are judged, the earliest first*)
    fun judge_pending () =
      if ! stopped then ()
      else
        (case find_first (Keytab.defined (! in_result) o #1) (! pending) of
          SOME recorded =>
           (Unsynchronized.change pending (remove (op =) recorded);
            judge recorded; judge_pending ())
        | NONE => ());

    fun record key frame =
      let val i = length (#alts (the_entry key)) in
        map_entry key (fn {solved, alts, waiting} =>
          {solved = solved, alts = alts @ [alt_of frame], waiting = waiting});
        Unsynchronized.change pending (fn recorded => recorded @ [(key, i)]);
        if is_some (! first) then judge_pending () else ()
      end;


    (* a branch *)

    fun run (b as {eff, ncond, nrules, items, frames}: ('g, 'r, 'c) branch) =
      (case items of
        [] =>
          (*the first solution, which alone shows one solution, enters the result: its
            conditions are simplified now; where that stops the search, the others stay as
            they are written*)
         (first := SOME eff;
          admit (! admitted);
          if eff = 0 then stopped := true else judge_pending ())
      | Done {key, goal, eff = eff0, ncond = ncond0, nrules = nrules0} :: items' =>
          let
            val own as (own_eff, own_ncond, _) = (eff - eff0, ncond - ncond0, nrules - nrules0);
            val {solved, waiting, ...} = the_entry key;
          in
            (case solved of
              SOME (first_eff, _, _) =>
                (*recorded where it ties with the first solution, unless the first leaves no
                  leap to the user.  Only a branch that has waited by WAIT can come with a
                  cheaper one, which is dropped like a dearer one*)
                if own_eff = first_eff andalso first_eff > 0 then record key (hd frames) else ()
            | NONE =>
               (map_entry key (K {solved = SOME own, alts = [alt_of (hd frames)], waiting = []});
                if own_ncond = 0 andalso not (Inttab.defined (! unconditional_keys) (#1 key))
                then
                 (Unsynchronized.change unconditional_keys (Inttab.update (#1 key, key));
                  on_solved goal (unconditional_solutions key))
                else ();
                List.app push (rev waiting);
                run {eff = eff, ncond = ncond, nrules = nrules, items = items',
                  frames = close (goal, key) (tl frames)}))
          end
      | Todo {goal, dist, steps} :: items' =>
          let val ancestors = under_way items' in
            (case
              SOME (key_of (situation dist steps ancestors) goal)
                handle WAIT k => (wait k b; NONE) | ASIDE => NONE
             of
              NONE => ()
            | SOME id =>
                let val key = the_default (id, dist) (Inttab.lookup (! unconditional_keys) id) in
                  (case Keytab.lookup (! table) key of
                    SOME {solved = SOME (eff1, ncond1, nrules1), ...} =>
                      let
                        val b' =
                          {eff = eff + eff1, ncond = ncond + ncond1, nrules = nrules + nrules1,
                           items = items', frames = close (goal, key) frames};
                      in
                        if eff + eff1 >= max_leaps then ()
                        (*dearer now: other branches may come first*)
                        else if eff1 > 0 orelse ncond1 > 0 then push b'
                        else run b'
                      end
                  | SOME _ => wait key b
                  | NONE =>
                      (*not entered again while the same goal is being solved below on this
                        branch, at whatever distance*)
                      (case find_first (fn (_, k) => #1 k = id) ancestors of
                        SOME (_, k) => wait k b
                      | NONE => expand b key goal dist steps items'))
                end)
          end)

    and expand ({eff, ncond, nrules, frames, ...}: ('g, 'r, 'c) branch) key goal dist steps
        items' =
      let
        val _ =
          Unsynchronized.change table
            (Keytab.update (key, {solved = NONE, alts = [], waiting = []}));
        val done = Done {key = key, goal = goal, eff = eff, ncond = ncond, nrules = nrules};
        fun apply ({rule, premises, leap}: ('g, 'r, 'c) step) =
          let
            val goals = map_filter (fn Subgoal goal => SOME goal | Condition _ => NONE) premises;
            val conditional =
              exists (fn Condition c => not (trivial (as_written c)) | Subgoal _ => false) premises;
            val eff' = if conditional then eff + dist + leap else eff;
          in
            if unconditional andalso conditional then ()
            else if not (null goals) andalso steps + dist >= max_search_distance then ()
            else if eff' >= max_leaps then ()
            else
              push
               {eff = eff', ncond = if conditional then ncond + 1 else ncond,
                nrules = nrules + 1,
                items =
                  map (fn (g, keeps) =>
                    Todo {goal = g, dist = if keeps then dist else dist + leap, steps = steps + 1})
                    goals @ done :: items',
                frames =
                  {rule = rule, premises = premises, closed = [], dist = dist, steps = steps} ::
                    frames}
          end;
      in List.app apply (steps_of (situation dist steps [(goal, key)]) goal) end;


    (* the queue is worked off *)

    fun work () =
      if ! stopped then ()
      else
        (case Queue.min (! queue) of
          NONE => ()
        | SOME (key, b) =>
            (*no branch left that can tie with the first solution*)
            if (case ! first of SOME distance => hd key > distance | NONE => false) then ()
            else (Unsynchronized.change queue (Queue.delete key); run b; work ()));

    val cut_short =
      (push
        {eff = 0, ncond = 0, nrules = 0,
         items = [Todo {goal = top, dist = top_dist, steps = top_steps}], frames = []};
       work (); false)
      handle STOP => true;
  in
    (case ! first of
      NONE => Failed (if cut_short then Stopped else No_Plan)
    | SOME distance =>
        let val (conditions, count) = evaluate lenient (! admitted) in
          Found
           {derivation =
              derivation lenient top (the (build (! admitted) (derivation lenient) top_key)),
            conditions = conditions, distance = distance, count = count, cut_short = cut_short}
        end)
  end;

(*the top goal is told first: a search that this stops, or whose top goal cannot be told,
  finds nothing*)
fun search (problem as {key, ...}: ('g, 'w, 'r, 'c, 's) problem) limits
    (start as {goal, dist, steps}) =
  (case
    SOME (SOME (key {dist = dist, steps = steps, under_way = []} goal) handle ASIDE => NONE)
      handle STOP => NONE
   of
    SOME (SOME id) => search_told problem limits start id
  | SOME NONE => Failed No_Plan
  | NONE => Failed Stopped);

end;



(*** the goals that a call tells ***)

(*Goals told, counted as Simp_Steps counts simplifier steps: each on the counter of its call and
  on those of the closings around it; the one that a counter refuses raises the STOP of the
  kernel*)
structure Goal_Count = Bounded_Count(exception EXCEEDED = Concept_Search_Kernel.STOP);



(*** the search on the intro table ***)

signature CONCEPT_SEARCH =
sig
  val goal_limit: int Config.T
  val condition_solver_goal_limit: int Config.T
  val max_search_distance: int Config.T
  val max_leaps: int Config.T
  val max_solution_number: int Config.T
  val has_applicable_rule: Proof.context -> term -> bool
  type closing = {solver: Simplifier.solver, bound: int option}
  val lookup_solver: Simplifier.solver
  val no_closing: closing
  val lookup_only: closing
  val rewriting_and_lookup: simpset option -> int option -> closing
  val simplifier: int option -> closing
  val with_premises: thm list -> Proof.context -> Proof.context
  type found = {derivation: Concept_Intro_Table.derivation, closed: thm list}
  val search: {max_distance: int option, closing: closing} -> Proof.context -> term ->
    found Concept_Intro_Table.result
  val search_with_counts: {max_distance: int option, closing: closing} -> Proof.context ->
    term -> found Concept_Intro_Table.result * {keys: int, goals: int}  (*for tests*)
  val search_unconditional: closing -> Proof.context -> term -> found option
  val closing_run_for_tests: closing -> Proof.context -> term -> term * thm option option
  val fact_rule_for_tests: thm -> thm option
  val tidy: Proof.context -> found -> {conditions: term list, proof: thm lazy}
  val prove: Proof.context -> found -> thm
end;

structure Concept_Search: CONCEPT_SEARCH =
struct

structure Intro = Concept_Intro_Table;
structure Kernel = Concept_Search_Kernel;


(** options **)

(*the goals that one call may tell, and those that the searches inside one closing of a condition
  may tell: both read by the outermost search of a call, for the whole call*)
val goal_limit =
  Attrib.setup_config_int \<^binding>\<open>concept_fact_goal_limit\<close> (K 10000);
val condition_solver_goal_limit =
  Attrib.setup_config_int \<^binding>\<open>concept_fact_condition_solver_goal_limit\<close>
    (K 1000);
val max_search_distance =
  Attrib.setup_config_int \<^binding>\<open>concept_fact_max_search_distance\<close> (K 100);
val max_leaps = Attrib.setup_config_int \<^binding>\<open>concept_fact_max_leaps\<close> (K 20);
val max_solution_number =
  Attrib.setup_config_int \<^binding>\<open>concept_fact_max_solution_number\<close> (K 10);



(** goals and conditions **)

(*what stands around the fact of a concept premise !!xs. H1 ==> ... ==> Hn ==> C t (4.1 of the
  search plan): the parameters, each the name of its binder with the free variable that the
  fact and the hypotheses have for it, and the hypotheses.  Nothing stands around a fact where
  there are neither.  The hypotheses in force at a goal are a wrapper too: the premises in force
  where the search starts (local_prems_of), then those that the wrappers on the path from the
  top goal down to the goal add (stands_under: a copy of hypotheses in force adds none), the
  outermost first*)
type wrapper = {params: (string * (string * typ)) list, hyps: term list};

val no_wrapper: wrapper = {params = [], hyps = []};

fun same_wrapper ({params, hyps}: wrapper, {params = params', hyps = hyps'}: wrapper) =
  params = params' andalso eq_list (op aconv) (hyps, hyps');

(*A from !!xs. A at the parameters of a wrapper*)
fun at_params cert ({params, ...}: wrapper) = fold (Thm.forall_elim o cert o Free o #2) params;

(*The hypotheses in force at a goal of the form form_prop: those at the goal it comes from, then
  those of its own wrapper, unless the wrapper is a copy of hypotheses in force: at one instance
  of its parameters that the form does not have, each of its hypotheses is one in force.  A copy
  adds no hypothesis; its parameters are added all the same, they only bind*)
fun stands_under thy (outer: wrapper) ({params, hyps}: wrapper) form_prop : wrapper =
  let
    val own = filter_out (fn (_, v) => Logic.occs (Free v, form_prop)) params;
    val idx = fold (Integer.max o Term.maxidx_of_term) (form_prop :: #hyps outer @ hyps) ~1 + 1;
    val schematic =
      Term.subst_free (map (fn (_, (x, T)) => (Free (x, T), Var ((x, idx), T))) own);
    (*only the parameters are instantiated: a variable of a rule matches itself*)
    fun only_own (tyenv, tenv) =
      Vartab.forall (fn (v, (S, T)) => T = TVar (v, S)) tyenv andalso
      Vartab.forall (fn ((x, i), (T, t)) => i = idx orelse t = Var ((x, i), T)) tenv;
    fun onto _ [] = true
      | onto env (h :: hs) =
          exists (fn h' =>
            (case try (Pattern.match thy (schematic h, h')) env of
              SOME env' => only_own env' andalso onto env' hs
            | NONE => false)) (#hyps outer);
    val copy = not (null hyps) andalso onto (Vartab.empty, Vartab.empty) hyps;
  in {params = #params outer @ params, hyps = #hyps outer @ (if copy then [] else hyps)} end;

(*a goal of a search around that is under way: that search, its entry*)
type mark = serial * (int * int);

(*What a search knows of a goal.  Untold: it has no form; the marks are the goals under way
  around the search that have kept it so.  Told: its form; outside: its theorem, where another
  search of the call has proved it without conditions; around: the hypotheses in force at it*)
datatype told =
    Untold of mark list
  | Told of {form: Intro.form, outside: thm lazy option, around: wrapper};

(*prop: C t as written; wrapper: its own; outer: the hypotheses in force at the goal it comes
  from*)
type goal = {prop: term, told: told Unsynchronized.ref, wrapper: wrapper, outer: wrapper};

fun goal_of outer wrapper prop : goal =
  {prop = prop, told = Unsynchronized.ref (Untold []), wrapper = wrapper, outer = outer};

(*of a goal that has been told*)
fun told_of ({told, ...}: goal) =
  (case ! told of
    Told told' => told'
  | Untold _ => raise Fail "Concept_Search.told_of: a goal that is not told");
val form_prop_of = Intro.form_prop o #form o told_of;

(*How the conditions of a call are closed: solver closes the subgoal of a condition, the
  condition under the parameters and the hypotheses in force where it stands, which it gets in
  HHF normal form; bound: on the simplifier steps of one run of it.  The goals that the
  searches inside one run tell are bounded for the whole call, by
  concept_fact_condition_solver_goal_limit.  A solver ends by itself or by one of the two
  bounds, catches no exception that it does not raise (so the STOP of a search inside it
  passes), and gives the same for the same subgoal in the same context*)
type closing = {solver: Simplifier.solver, bound: int option};

(*the bounds of one run of the solver of a closing: on its simplifier steps, and on the goals
  that the searches inside it tell*)
datatype bound = Steps | Goals;

(*what became of the subgoal of a condition: the solver of that name closed it, or its run
  reached that bound*)
datatype how = Solved of string | Bound of bound;

(*A condition as a rule leaves it, with what the selector Simpset and the closing make of it.
  simp: cond == what is given to the user, in beta-eta normal form like cond, where the two
  differ; closed: H1 ==> ... ==> Hn ==> what is given to the user, the Hi the hypotheses of
  around, where a closing has closed it; how: the subgoal that the closing took, with what became
  of it; around: the hypotheses in force where the condition stands*)
type cond =
 {cond: term, simp: Intro.equation option, closed: thm option, how: (term * how) option,
  around: wrapper};

fun intro_cond ({cond, simp, closed, ...}: cond) = {cond = cond, simp = simp, closed = closed};
fun of_intro {cond, simp, closed} : cond =
  {cond = cond, simp = simp, closed = closed, how = NONE, around = no_wrapper};
fun written around cond : cond =
  {cond = cond, simp = NONE, closed = NONE, how = NONE, around = around};

fun is_true prop = prop aconv \<^prop>\<open>True\<close>;
val shown = Intro.shown_condition o intro_cond;
fun holds (c: cond) = is_some (#closed c) orelse is_true (shown c);

(*cond == what the selector Simpset makes of it, in beta-eta normal form, where the two differ*)
fun selector_equation ctxt cond =
  if Concept_Type.may_rewrite ctxt cond then
    let
      val eq =
        Concept_Type.fixing ctxt [cond] (fn ctxt' => fn _ => fn fix =>
          (Concept_Type.selector_conv ctxt' then_conv Drule.beta_eta_conversion)
            (Thm.cterm_of ctxt' (fix cond)));
    in if Thm.is_reflexive eq then NONE else SOME eq end
  else NONE;

(*th, then the conjuncts of its proposition (th again where it is no conjunction).  The test
  comes first: HOLogic.conj_elims fails on Trueprop (f a b) only after instantiating its rule*)
fun with_conjuncts th =
  let
    fun conjuncts th =
      (case Thm.prop_of th of
        \<^Const_>\<open>Trueprop for \<^Const_>\<open>conj for _ _\<close>\<close> =>
          let val (th1, th2) = HOLogic.conj_elim th in conjuncts th1 @ conjuncts th2 end
      | _ => [th]);
  in th :: conjuncts th end;

(*a theorem of ct from one of the beta-eta normal form of ct*)
fun of_normal_form ct th = Thm.equal_elim (Thm.symmetric (Drule.beta_eta_conversion ct)) th;

(*conditions are read as they are given to the user; wrapper: that of a goal*)
fun reading (wrapper: 'g -> wrapper) : ('g, wrapper, cond) Kernel.reading =
  {wrapper = (fn {params = [], hyps = []} => NONE | w => SOME w) o wrapper,
   trivial = holds, same = fn (c, c') => shown c aconv shown c', same_wrapper = same_wrapper};

(*the conditions in solutions, at every depth*)
fun conds (solutions: ('g, 'r, cond) Kernel.solution list) =
  solutions |> maps (fn {premises, ...} =>
    premises |> maps
      (fn Kernel.Subgoal (Kernel.Derivation {solutions, ...}) => conds solutions
        | Kernel.Condition c => [c]));

(*with concept_fact_trace: what has closed the conditions of a result, those that rules leave
  and then those that join solutions (joined), and the runs on them that reached a bound of the
  closings of the call: steps, goals*)
fun trace_conditions ctxt {steps, goals} (Kernel.Derivation {solutions, ...}) joined =
  if Config.get ctxt Concept_Type.trace then
    let
      val show = Syntax.string_of_term ctxt;
      fun stopped c n unit =
        "the simplification of a condition stopped: it reached its bound of " ^
        string_of_int n ^ " " ^ unit ^ (if n = 1 then "" else "s") ^ ".\n  simplifying: " ^ show c;
      fun line (c, Solved name) = "a condition was closed by " ^ name ^ ":\n  condition: " ^ show c
        | line (c, Bound Steps) = stopped c (the steps) "simplifier step"
        | line (c, Bound Goals) = stopped c goals "goal";
    in
      List.app (tracing o line) (distinct (op =) (map_filter #how (conds solutions) @ joined))
    end
  else ();



(** the solvers of conditions **)

(*What the context in which the solver of a call runs tells the ready-made solvers, put where
  that context is made: in_force, the number of the hypotheses in force that the subgoal has
  after its parameters, the condition following them; closing, the closing simpset of the
  call, without the rules of the facts in hand*)
structure Solver_Context = Proof_Data
(
  type T = {in_force: int, closing: Concept_Type.closing_simpset} option;
  fun init _ = NONE;
);

(*The facts in hand are the forms of the facts of the context that the lookup table holds, each
  by its parts: the fact as written and as it was simplified when it came in, opened at its
  conjunctions and universal quantifications.  facts_in_hand and fact_rules are all that the
  search reads of them.

  facts_in_hand: for c, in beta-eta normal form, a theorem of c among the premises and their
  conjuncts, each in beta-eta normal form, else an instance of a form.  Nothing in c is
  instantiated*)
fun facts_in_hand ctxt prems c =
  (case
    find_first (fn th => Envir.beta_eta_contract (Thm.prop_of th) aconv c)
      (maps with_conjuncts prems)
   of
    SOME th => SOME (Conv.fconv_rule Drule.beta_eta_conversion th)
  | NONE => Intro.lookup_fact ctxt c);

(*The rule of a form F of the lookup table, a proposition of HOL that is not True: F == True,
  made of the form itself by Eq_TrueI, so that nothing is oriented or taken apart (the owner's
  decision of 2026-11-29 09:26).  None where F has a schematic variable at its head: no rule of
  the simplifier can have such a left side*)
fun fact_rule th =
  (case Thm.prop_of th of
    \<^Const_>\<open>Trueprop for t\<close> =>
      if is_Var (Term.head_of t) then NONE else SOME (th RS @{thm Eq_TrueI})
  | _ => NONE);

val fact_rule_for_tests = fact_rule;

(*the rules of the facts in hand of a context*)
fun fact_rules ctxt = map_filter fact_rule (Intro.lookup_table ctxt);

(*a theorem of the conclusion ct of a subgoal by facts_in_hand, from the premises of the
  subgoal and those of the simplifier where it is looked up*)
fun looked_up ctxt prems ct =
  facts_in_hand ctxt (prems @ Simplifier.prems_of ctxt) (Envir.beta_eta_contract (Thm.term_of ct))
  |> Option.map (of_normal_form ct);

(*The solver that looks up facts: it closes a subgoal whose conclusion as it stands looked_up
  gives, or one of its premises taken as a rule, each premise of that solved by a premise of the
  subgoal whose own premises are assumptions there (solve_tac): so a condition that is a
  premise in force, unless a premise of a premise of it has premises of its own.  A subgoal
  with parameters or premises is focused for that.  Nothing in the subgoal is instantiated: its
  variables are fixed where the solver runs, and only those of the premises taken as rules get
  a value*)
val lookup_solver =
  let
    fun close ctxt prems ct =
      (case looked_up ctxt prems ct of
        SOME th => match_tac ctxt [th]
      | NONE => SOLVED' (match_tac ctxt prems THEN_ALL_NEW solve_tac ctxt prems));
    val focused =
      Subgoal.FOCUS_PREMS (fn {context = ctxt, prems, concl, ...} => close ctxt prems concl 1);
    fun lookup_tac ctxt =
      CSUBGOAL (fn (goal, i) =>
        (case Thm.term_of goal of
          \<^Const_>\<open>Pure.all _ for _\<close> => focused ctxt i
        | \<^Const_>\<open>Pure.imp for _ _\<close> => focused ctxt i
        | _ => close ctxt [] goal i));
  in Simplifier.mk_solver "concept_fact lookup" lookup_tac end;

(*The solver that looks up facts; else asm_full_simp_tac on the subgoal, in the simpset of the
  context of the solver, where each form of a fact in hand acts by its rule F == True*)
val simplifier_solver =
  Simplifier.mk_solver "the simplifier" (fn ctxt =>
    Simplifier.solver ctxt lookup_solver ORELSE' Simplifier.asm_full_simp_tac ctxt);

(*The former scheme: the solver that looks up facts; else the condition, what follows the
  parameters and the hypotheses in force of the subgoal (Solver_Context), rewritten once as a
  whole as in asm_lr_rewrite, so that its own premises are assumed for its conclusion, in the
  given simpset at simp depth 0 or else in the closing simpset of the call, without the rules of
  the facts in hand.  The hypotheses in force are premises of the simplifier there, as they
  stand, and no rewrite rules, but for those that the simplifier had assumed around the
  outermost search, whose rules the closing simpset of the call has.  Closed where it becomes
  True or looked_up then gives it.  Outside the context of a solver: no hypothesis in force,
  the simpset of the context*)
fun rewriting_tac given ctxt =
  Simplifier.solver ctxt lookup_solver ORELSE'
    Subgoal.FOCUS_PREMS (fn {context = ctxt', prems, asms, concl, ...} =>
      let
        val (in_force, closing) =
          (case Solver_Context.get ctxt' of
            SOME {in_force, closing} => (in_force, SOME closing)
          | NONE => (0, NONE));
        (*the hypotheses in force, each assumed as it stands (the focus has them in HHF normal
          form); the own premises of the condition as the focus has them*)
        val hyps = map Thm.assume (take in_force asms);
        val own = drop in_force prems;
        val cond = Drule.list_implies (map Thm.cprop_of own, concl);
        val simpset =
          (case (given, closing) of
            (SOME ss, _) =>
              Concept_Type.put_closing_simpset (Concept_Type.closing_simpset ctxt' ss) ctxt'
              |> Simplifier.add_prems (Simplifier.prems_of ctxt')
          | (NONE, SOME cs) => Concept_Type.put_closing_simpset cs ctxt'
          | (NONE, NONE) => ctxt');
        val rewriting = Simplifier.add_prems hyps simpset;
        val eq = (Simplifier.asm_lr_rewrite rewriting then_conv Drule.beta_eta_conversion) cond;
        val rhs = Thm.rhs_of eq;
        val closed =
          if is_true (Thm.term_of rhs) then SOME @{thm TrueI} else looked_up ctxt' hyps rhs;
        (*the conclusion, from the condition and its own premises*)
        fun conclusion th = Drule.implies_elim_list (Thm.equal_elim (Thm.symmetric eq) th) own;
      in
        (case closed of
          SOME th => match_tac ctxt' [conclusion th] 1
        | NONE => no_tac)
      end) ctxt;

val contextual_rewriting = Simplifier.mk_solver "rewriting and lookup" (rewriting_tac NONE);

(*the ready-made closings: none; the lookup alone; the former scheme in the contextual or the
  given simpset, and the simplifier, each with a bound on its steps or without*)
val no_closing: closing = {solver = Simplifier.mk_solver "nothing" (K (K no_tac)), bound = NONE};

val lookup_only: closing = {solver = lookup_solver, bound = NONE};

fun rewriting_and_lookup given bound : closing =
  {solver =
    (case given of
      NONE => contextual_rewriting
    | SOME _ => Simplifier.mk_solver "rewriting and lookup" (rewriting_tac given)),
   bound = bound};

fun simplifier bound : closing = {solver = simplifier_solver, bound = bound};



(** the rules on a goal **)

fun match ctxt form entry = Option.map (pair entry) (Intro.match_rule ctxt entry form);

fun has_applicable_rule ctxt goal =
  (case Intro.form_of_goal ctxt goal of
    SOME form => exists (is_some o match ctxt form) (Intro.entries_for ctxt form)
  | NONE => false);

(*how a goal is solved: by a rule on it, or as another search of this call has proved it: by
  the theorem of the form of the goal*)
datatype rule =
    Rule of {entry: Intro.entry, matched: Intro.matched}
  | Outside of thm lazy;

(*the leap of a rule on a goal (4.2 of the search plan): none for a rule that the system marks
  as safe, where the structure of the goal gives that of the rule; else the concept distance,
  at least 1 where it does not give it, and 1 more for an unsafe rule*)
fun leap ({safety, ...}: Intro.entry) ({concept_distance, how, ...}: Intro.matched) =
  let val reached = (case how of Intro.As_Written => true | Intro.Converted r => #reached r) in
    if safety = Intro.Safe_By_System andalso reached then 0
    else
      (if reached then concept_distance else Int.max (concept_distance, 1)) +
      (if safety = Intro.Unsafe then 1 else 0)
  end;

(*the wrapper of a concept premise and its fact: each !! gives a free variable of a new name,
  wherever it stands among the ==>, kept with the name of the binder*)
fun open_premise names prem =
  let
    fun strip (params, hyps) (\<^Const_>\<open>Pure.all T for \<open>Abs (x, _, body)\<close>\<close>) =
          let
            val x0 = (case Name.clean x of "" => "x" | x0 => x0);
            val x' = Unsynchronized.change_result names (Name.variant x0);
          in strip ((x0, (x', T)) :: params, hyps) (Term.subst_bound (Free (x', T), body)) end
      | strip (params, hyps) (\<^Const_>\<open>Pure.imp for hyp body\<close>) =
          strip (params, hyp :: hyps) body
      | strip (params, hyps) fact = ({params = rev params, hyps = rev hyps}: wrapper, fact);
  in strip ([], []) prem end;

(*The steps on a goal that has been told.  Proved by another search of the call: the one step
  that takes that theorem.  Else the rules on the goal, of the concept C on the structure t: a
  concept premise becomes a goal, which comes from this one; it stays at the distance of the
  goal where it speaks of t itself, at C or at a concept that C gives.  Every other premise is a
  condition: close tries to close each in the situation under the hypotheses in force at the
  goal, up to the first that stays open.  The kernel makes them once for an entry, in the
  situation in which the entry is first entered; what a closing gives depends on that situation
  and on the table of the call*)
fun steps close ctxt names situation goal =
  (case told_of goal of
    {outside = SOME th, ...} => [{rule = Outside th, premises = [], leap = 0}]
  | {form, around, ...} =>
      let
        val thy = Proof_Context.theory_of ctxt;
        val C = Intro.form_concept form and t = Intro.form_structure_term form;
        fun premises [] _ = []
          | premises (prem :: prems) trying =
              if Intro.is_concept_premise thy prem then
                let
                  val (wrapper, fact) = open_premise names prem;
                  val (C', _, t') = the (Intro.dest_fact thy fact);
                  val keeps =
                    t' aconv t andalso
                      (C' = C orelse is_some (Concept_Package.entailment thy C C'));
                in Kernel.Subgoal (goal_of around wrapper fact, keeps) :: premises prems trying end
              else
                let val c = if trying then close situation around prem else written around prem
                in Kernel.Condition c :: premises prems (trying andalso holds c) end;
        fun step (entry: Intro.entry, matched: Intro.matched) =
          {rule = Rule {entry = entry, matched = matched},
           premises = premises (#premises matched) true, leap = leap entry matched};
      in map step (map_filter (match ctxt form) (Intro.entries_for ctxt form)) end);



(** derivations **)

fun solution_of ({rule = Outside th, premises = _}: (goal, rule, cond) Kernel.solution) =
      Intro.Solution {entry = NONE, rule = th, converted = false, premises = []}
  | solution_of {rule = Rule {entry, matched}, premises} =
      Intro.Solution
       {entry = SOME entry, rule = #rule matched,
        converted =
          (case #how matched of Intro.As_Written => false | Intro.Converted _ => true),
        premises = map premise_of premises}
and premise_of (Kernel.Subgoal (derivation as Kernel.Derivation {goal, ...})) =
      let val {params, hyps} = #wrapper goal
      in Intro.Concept {params = params, hyps = hyps, derivation = derivation_of derivation} end
  | premise_of (Kernel.Condition c) = Intro.Remaining (intro_cond c)
and derivation_of (Kernel.Derivation {goal, solutions}) =
  Intro.Goal
   {goal = #prop goal, form = Intro.form_equation (#form (told_of goal)),
    solutions = map solution_of solutions};



(** the conditions for the user **)

(*a literal of the conditions as a formula, and as the proposition for the user: a condition as
  it is shown, a disjunction as one formula, a literal under a wrapper as its proposition under
  the wrapper*)
fun literal_formula (Kernel.Cond c) = Intro.formula_of (shown c)
  | literal_formula (Kernel.Or branches) = foldr1 HOLogic.mk_disj (map conjunction branches)
  | literal_formula (Kernel.Under (w, lit)) = Intro.formula_of (under_formula w lit)
and conjunction lits = foldr1 HOLogic.mk_conj (map literal_formula lits)
and under_formula w lit = Intro.under w (HOLogic.mk_Trueprop (literal_formula lit));

fun literal_prop (Kernel.Cond c) = shown c
  | literal_prop (Kernel.Under (w, lit)) = Intro.under w (literal_prop lit)
  | literal_prop lit = HOLogic.mk_Trueprop (literal_formula lit);

(*What a search finds.  closed: of the conditions of the derivation that join solutions, those
  that the closing of the call has closed, each by the theorem H1 ==> ... ==> Hn ==> the
  proposition for the user, the Hi the premises in force where the search started*)
type found = {derivation: Intro.derivation, closed: thm list};

(*whether the theorem of a closing is that of a proposition, and that proposition from it, the
  hypotheses in force assumed*)
fun closes prop th =
  let val n = Thm.nprems_of th - Logic.count_prems prop
  in n >= 0 andalso funpow n (#2 o Logic.dest_implies) (Thm.prop_of th) aconv prop end;

fun in_force prop th =
  Drule.implies_elim_list th
    (map Thm.assume (take (Thm.nprems_of th - Logic.count_prems prop) (Thm.cprems_of th)));

(*The conditions that a derivation leaves, made simpler (4.3 of the search plan), without
  those that are closed, each as a proposition for the user in the order in which the
  derivation has them, and the theorem R1 ==> ... ==> Rr ==> conditions_of the derivation.

  The theorem is built along the derivation, with what holds at each place: the literals of the
  conditions, each with the theorem of its formula.  A disjunction among them is taken apart
  as soon as it holds, and what follows is done under each of its branches; under a wrapper,
  what the conditions have under the same wrapper holds too.  A goal is then proved by its
  first alternative all of whose premises hold.  So the derivation is walked once for each
  choice of branches: at most 2^(n - 1) times where the conditions show n solutions, which
  concept_fact_max_solution_number bounds*)
fun tidy ctxt ({derivation, closed}: found) =
  let
    fun kernel_of wrapper (Intro.Goal {solutions, ...}) =
      Kernel.Derivation
       {goal = wrapper,
        solutions = solutions |> map (fn Intro.Solution {premises, ...} =>
          {rule = (),
           premises = premises |> map
            (fn Intro.Concept {params, hyps, derivation} =>
                  Kernel.Subgoal (kernel_of {params = params, hyps = hyps} derivation)
              | Intro.Remaining c => Kernel.Condition (of_intro c))})};
    val read = reading I;
    val conj = Kernel.conditions read (kernel_of no_wrapper derivation);
    val formula = literal_formula and prop = literal_prop;
    fun closed_by lit = find_first (closes (prop lit)) closed;
    (*the same proposition once*)
    val conditions =
      distinct (op aconv) (map prop (filter_out (is_some o closed_by) conj));

    fun prove () =
      Concept_Type.fixing ctxt (map Thm.prop_of closed @ Intro.derivation_terms derivation)
        (fn ctxt' => fn freeze => fn fix =>
          let
            val cert = Thm.cterm_of ctxt' o fix;
            val formula_conv = Intro.formula_conv ctxt';

            val conj_intro = foldr1 (uncurry HOLogic.conj_intr);

            (*A from !!xs. Hs ==> A at the parameters of the wrapper, its hypotheses assumed;
              and back*)
            fun instance (w as {hyps, ...}: wrapper) th =
              Drule.implies_elim_list (at_params cert w th) (map (Thm.assume o cert) hyps);
            fun generalize ({params, hyps}: wrapper) th =
              th |> fold_rev (Thm.implies_intr o cert) hyps
              |> fold_rev (Thm.forall_intr o cert o Free o #2) params;

            (*the theorem of the formula of a literal, from that of its proposition*)
            fun fact (Kernel.Under (w, lit)) th =
                  fact lit (instance w th) |> generalize w |> Conv.fconv_rule formula_conv
              | fact (Kernel.Cond _) th = Conv.fconv_rule formula_conv th
              | fact (Kernel.Or _) th = th;

            (*what holds under a wrapper by a literal under the same wrapper*)
            fun opened w (Kernel.Under (w', lit), th) =
                  if #same_wrapper read (w, w') then
                    [(lit,
                      Intro.prop_of_formula ctxt' (fix (under_formula w' lit)) th
                      |> instance w')]
                  else []
              | opened _ _ = [];

            (*the same theorem under each branch of the disjunction th, if go_on gives one under
              each: then that theorem*)
            fun cases th branches go_on =
              (case branches of
                branch :: (rest as _ :: _) =>
                  let
                    val (P, Q) = (conjunction branch, formula (Kernel.Or rest));
                    val (cP, cQ) = apply2 (cert o HOLogic.mk_Trueprop) (P, Q);
                  in
                    (case (go_on (branch, Thm.assume cP), cases (Thm.assume cQ) rest go_on) of
                      (SOME th1, SOME th2) =>
                        SOME
                          (Intro.disj_elim th (Thm.implies_intr cP th1)
                            (Thm.implies_intr cQ th2))
                    | _ => NONE)
                  end
              | _ => go_on (the_single branches, th));

            (*go_on with more literals that hold; a disjunction among them is taken apart*)
            fun with_facts [] known go_on = go_on known
              | with_facts ((Kernel.Or branches, th) :: more) known go_on =
                  cases th branches (fn (branch, th') =>
                    with_facts ((branch ~~ Concept_Package.conjuncts (length branch) th') @ more)
                      known go_on)
              | with_facts (held :: more) known go_on = with_facts more (held :: known) go_on;

            fun disj_intro rule (P, Q) th =
              Thm.implies_elim
                (Drule.infer_instantiate ctxt' [(("P", 0), cert P), (("Q", 0), cert Q)] rule) th;

            (*the theorem of what a derivation leaves, from the literals that hold*)
            fun goal known (Intro.Goal {goal = g, form, solutions}) =
              let
                fun alone solution =
                  Intro.conditions_of (Intro.Goal {goal = g, form = form, solutions = [solution]});
                fun all [] = SOME []
                  | all (p :: ps) =
                      (case premise known p of
                        SOME th => Option.map (cons th) (all ps)
                      | NONE => NONE);
                fun solved (Intro.Solution {premises, ...}) =
                  all premises |> Option.map (fn [] => @{thm TrueI} | ths => conj_intro ths);
                fun first [] = NONE
                  | first [solution] = solved solution
                  | first (solution :: more) =
                      let
                        val alternatives =
                          (alone solution, foldr1 HOLogic.mk_disj (map alone more));
                      in
                        (case solved solution of
                          SOME th => SOME (disj_intro @{thm disjI1} alternatives th)
                        | NONE => Option.map (disj_intro @{thm disjI2} alternatives) (first more))
                      end;
              in first solutions end
            and premise known (Intro.Remaining c0) =
                  let val c = of_intro c0 in
                    if #trivial read c then SOME @{thm TrueI}
                    else
                      known |> get_first
                        (fn (Kernel.Cond c', th) => if #same read (c, c') then SOME th else NONE
                          | _ => NONE)
                  end
              | premise known (Intro.Concept {params, hyps, derivation = d}) =
                  (case #wrapper read {params = params, hyps = hyps} of
                    NONE => goal known d
                  | SOME w =>
                      with_facts (maps (opened w) known) known (fn known' => goal known' d)
                      |> Option.map (Conv.fconv_rule formula_conv o generalize w));

            (*a literal holds by the theorem of its closing, else by assumption*)
            fun held lit =
              (case closed_by lit of
                SOME th => in_force (fix (prop lit)) (freeze th)
              | NONE => Thm.assume (cert (prop lit)));
          in
            with_facts (map (fn lit => (lit, fact lit (held lit))) conj) []
              (fn known => goal known derivation)
            |> the |> fold_rev (Thm.implies_intr o cert) conditions
          end);
  in {conditions = conditions, proof = Lazy.lazy prove} end;

(*R1 ==> ... ==> Rr ==> the goal of the derivation, as it was given to the search: the
  conditions for the user, and nothing else.  The schematic variables, those of the goal and
  those that the rules leave, are fixed while the theorem is made and come back as they were*)
fun prove ctxt (found as {derivation, ...}: found) =
  let val tidied = Lazy.force (#proof (tidy ctxt found)) in
    Concept_Type.fixing ctxt (Thm.prop_of tidied :: Intro.derivation_terms derivation)
      (fn ctxt' => fn freeze => fn fix =>
        let
          val tidied' = freeze tidied;
          val conditions = Thm.cprems_of tidied';
        in
          Drule.implies_elim_list tidied' (map Thm.assume conditions)
          |> Intro.goal_thm ctxt' (Intro.map_derivation fix freeze derivation)
          |> Drule.implies_intr_list conditions
        end)
  end;



(** searches around a search **)

(*What a search tells the searches that are started while a goal or a condition of this one is
  simplified, by the selector Simpset or in a closing.  dist, steps: of the situation: a search
  inside goes on from them; under_way: the forms of the goals under way in the situation, each
  with its entry*)
type level = {id: serial, dist: int, steps: int, under_way: (term * (int * int)) list};

(*a goal proved without conditions by a search of the call, where no hypothesis but these
  premises was in force.  prems: the premises in force where that search started: the theorem
  holds where they are assumed; by: that search; thm: of the form of the goal, made when it is
  first used*)
type proved = {prems: term list, by: serial, thm: thm lazy};

(*The simpsets of a call, made once by the outermost search, both at simp depth 0.  closing:
  the closing simpset of the contextual simpset, that of the context or, where a run of the
  selector Simpset starts the search, the one that the first such run around has replaced;
  solver: the same with the rule of each form of a fact in hand (fact_rules), the simpset in
  which the solver of the call runs.  Two values: the former scheme rewrites in the first*)
type simpsets = {closing: Concept_Type.closing_simpset, solver: Concept_Type.closing_simpset};

(*the rules enter on a context that prints no warning for a rule that the simpset has already*)
fun call_simpsets ctxt =
  let
    val ss = the_default (Simplifier.simpset_of ctxt) (Concept_Type.replaced_simpset ctxt);
    val with_facts =
      Simplifier.simpset_map ctxt
        (Context_Position.set_visible false #> Simplifier.add_simps (fact_rules ctxt)) ss;
  in
    {closing = Concept_Type.closing_simpset ctxt ss,
     solver = Concept_Type.closing_simpset ctxt with_facts}
  end;

(*the premises in force at the entrance of a search, put by with_premises*)
structure Premises = Proof_Data
(
  type T = thm list;
  fun init _ = [];
);

(*The context of a search under these premises, each assumed as it stands (A |- A): their
  propositions are the outermost hypotheses in force at its top goal, beside those that the
  simplifier has assumed there, and stay so for the searches that the selector Simpset starts
  in it; whoever assumed them discharges them*)
val with_premises = Premises.put;

(*the outermost hypotheses in force of a search that starts in a context: the premises put by
  with_premises, then those that the simplifier has assumed there, each once: the simplifier of
  a closing assumes again, from the subgoal, what the simpset of the call has assumed already*)
fun local_prems_of ctxt =
  distinct (op aconv) (map Thm.prop_of (Premises.get ctxt @ Simplifier.assumed_prems ctxt));

(*The context in which the solver of a call runs on a subgoal with in_force hypotheses in
  force: ctxt with the simpset of the solver of the call and with the counters of ctxt (how the
  steps of a run count, run_solver decides), telling the ready-made solvers what Solver_Context
  holds.  The hypotheses in force reach the solver in the
  subgoal, and a search started in its run reads those that the simplifier assumes from it; so
  the premises put by with_premises are dropped here.  The simpset of the call keeps the
  premises of the context of the outermost search, those that the simplifier has assumed
  there, with their rules: the simplifier of a closing assumes them a second time from the
  subgoal, and local_prems_of reads them once*)
fun solver_context_of ({closing, solver}: simpsets) in_force ctxt =
  ctxt
  |> Concept_Type.put_closing_simpset solver
  |> Premises.put []
  |> Solver_Context.put (SOME {in_force = in_force, closing = closing});

(*what a bounded run gave: its result, or the bound that it reached*)
datatype 'a outcome = Gave of 'a | Reached of bound;

(*The run of the solver of a closing on a subgoal with in_force hypotheses in force, in the
  context of a solver made of ctxt, the schematic variables of the subgoal fixed, within the
  bounds of the closing: the first theorem without premises that it gives, or none; or the bound
  that it reached, and then restoring has put back what it saved.  With a bound, its simplifier
  steps count on a counter of their own alone, within that bound; without one it opens no
  counter, and they count on the counters open in ctxt, as the steps of the simplifier there
  do.  The goals that the searches inside
  it tell count on a counter of its own too, within goals, and on those around it: where one of
  those has reached its bound, STOP.  What it raises goes through, after restoring has put back
  what it saved*)
fun run_solver ({solver, bound}: closing) goals simpsets ctxt (in_force, subgoal) =
  let
    val {context = ctxt', fix, thaw_thm, ...} =
      Concept_Type.fix_schematics (solver_context_of simpsets in_force ctxt) [subgoal];
    val ct = Thm.cterm_of ctxt' (fix subgoal);
    (*the solver gets the subgoal in HHF normal form, as the subgoals of a proof state are: a
      condition with parameters of its own stands under the hypotheses in force otherwise, and
      a tactic that focuses a subgoal fails on that.  Those steps are steps of the run*)
    fun first ctxt'' =
      let
        val normal = Raw_Simplifier.rewrite_wrt ctxt'' true Drule.norm_hhf_eqs ct;
        val goal = Thm.rhs_of normal;
        (*Goal.finish gives the goal in beta normal form; the theorem states the subgoal as it
          stands, so that its premises are the hypotheses in force literally, which the
          wrappers, the entrance or the simplifier around discharge*)
        fun stated th =
          (if Thm.prop_of th aconv Thm.term_of goal then th
           else of_normal_form goal (Conv.fconv_rule Drule.beta_eta_conversion th))
          |> Thm.equal_elim (Thm.symmetric normal);
      in
        Seq.pull (Seq.filter Thm.no_prems (Simplifier.solver ctxt'' solver 1 (Goal.init goal)))
        |> Option.map (thaw_thm o stated o Goal.finish ctxt'' o #1)
      end;
    (*with a bound, the steps of the run count on a counter of their own alone; without one,
      they count where the simplification around the run counts*)
    val within_steps =
      (case bound of
        SOME n => Simp_Steps.limited n first o Simp_Steps.uncounted
      | NONE => SOME o first);
    fun bounded ctxt'' =
      (case Goal_Count.limited goals within_steps ctxt'' of
        NONE => Reached Goals
      | SOME NONE => Reached Steps
      | SOME (SOME result) => Gave result);
  in Concept_Type.with_restoring (fn Reached _ => true | Gave _ => false) bounded ctxt' end;

(*What the searches of one call from outside share.  proved: what they have proved without
  conditions, by the forms of the goals, the earliest first; levels: of the searches around,
  the innermost first; closing: of the call, with closing_goals, the goals that the searches
  inside one run of its solver may tell, and with its simpsets, made when first needed*)
structure Around = Proof_Data
(
  type T =
   {proved: proved list Termtab.table Unsynchronized.ref, levels: level list,
    closing: closing, closing_goals: int, simpsets: simpsets lazy} option;
  fun init _ = NONE;
);

(*What a run of the solver gave on a subgoal.  Closed: a theorem, by the solver of that name;
  it holds wherever the subgoal stands.  Open: none, which holds for that run only: at, the
  distance, the steps and the entries under way of its situation; proved, the table of the
  call when it started; bound, the bound of the closing that it reached*)
datatype memo =
    Closed of thm * string
  | Open of
     {at: int * int * (int * int) list, proved: proved list Termtab.table, bound: bound option};

(*A search ends without a solution free of conditions while goals of it cannot be told, or
  conditions of it are left open, because of goals under way around it: the marks of those.
  Each search around takes its own marks and passes the others on: where they kept a goal of it
  untold, the branch waits for one of them and the goal is told again later; where they ended a
  closing of it, the condition stays open*)
exception GIVE_UP of mark list;



(** the search **)

(*the key terms of goals, as key_term makes them, each with its key*)
structure Keys = Table(type key = bool * term val ord = prod_ord bool_ord Term_Ord.fast_term_ord);

(*the subgoals of conditions, each with the number of its hypotheses in force: the solver is
  told that number (Solver_Context), and H ==> c under no hypothesis is the same term as c
  under H*)
structure Subgoals = Table(type key = int * term val ord = prod_ord int_ord Term_Ord.fast_term_ord);

(*the key term of a goal that has been told: whether it is taken as proved by another search of
  the call, its form under the hypotheses in force at it.  Goals of one key term have literally
  the same hypotheses in force; goals of different key terms have one key only where served
  gives it*)
fun key_term {form, outside, around: wrapper} =
  (is_some outside, Logic.list_implies (#hyps around, Intro.form_prop form));

(*the hypotheses among hyps on which the closings in the solutions rest, at every depth: the
  premises of the theorem of a closed condition are the hypotheses in force around it*)
fun uses hyps (solutions: (goal, rule, cond) Kernel.solution list) =
  conds solutions
  |> maps (fn {closed = SOME _, around, ...} => #hyps around | _ => [])
  |> filter (member (op aconv) hyps)
  |> distinct (op aconv);

(*The search for a concept fact in a context that has the counters of goals of its call.
  max_leaps: no solution of this effective distance; unconditional: no rule that leaves a
  condition.  Every goal told counts on the counters of goals open in the context.  Whether a
  search is stopped is read from them: once one of them has reached its bound, the outermost
  search gives what it has, and a search inside another one gives nothing and raises STOP.  A
  search inside another one finds nothing where the distance and the number of steps that it
  starts from add up to concept_fact_max_search_distance.  With the result: the keys that the
  search has made, and the goals that it and the searches inside it have told*)
fun searched {max_leaps = leaps, unconditional, closing = given} ctxt0 prop =
    let
      val id = serial ();
      val around = Around.get ctxt0;
      val {proved, levels, closing, closing_goals, simpsets} =
        (case around of
          SOME around => around
        | NONE =>
            {proved = Unsynchronized.ref Termtab.empty, levels = [], closing = given,
             closing_goals = Config.get ctxt0 condition_solver_goal_limit,
             simpsets = Lazy.lazy (fn () => call_simpsets ctxt0)});
      val goals_before = the_default 0 (Goal_Count.count ctxt0);
      val local_prems = local_prems_of ctxt0;
      (*The context of this search, also for the theorems that are made of it later: without
        what the searches around tell, which holds only while they stand where they stood.  The
        premises put by with_premises stay: they are in force for the searches that the
        selector Simpset starts in a situation of this one (solver_context_of drops them).  A
        unit of the selector Simpset or a closing that does not give its result has proved
        nothing, unless a search that gives up ends it; the goals told in it stay counted*)
      val ctxt =
        Around.put NONE ctxt0
        |> is_none around ? Concept_Type.restoring (fn () =>
            let val tab = ! proved in fn SOME (GIVE_UP _) => () | _ => proved := tab end);
      val thy = Proof_Context.theory_of ctxt;
      (*whether a counter of goals open here has reached its bound: that of the call, or that
        of a closing around this search*)
      fun out_of_goals () = (case Goal_Count.room ctxt of SOME n => n < 0 | NONE => false);
      (*a search inside another one gives nothing from then on, whatever became of the STOP
        that the counter raised*)
      fun unless_stopped x =
        if is_some around andalso out_of_goals () then raise Kernel.STOP else x;

      (*the context for what the selector Simpset and a closing do in a situation of this
        search*)
      fun inside ({dist, steps, under_way}: goal Kernel.situation) =
        let
          val level: level =
            {id = id, dist = dist, steps = steps,
             under_way = map (apfst form_prop_of) under_way};
        in
          ctxt |> Around.put
            (SOME
              {proved = proved, levels = level :: levels, closing = closing,
               closing_goals = closing_goals, simpsets = simpsets})
        end;

      (*the marks of this search, and those of the searches around*)
      fun split_marks marks = List.partition (fn (id', _) => id' = id) marks;
      (*the goals that a give-up or a goal under way around this search has kept untold, each
        once; a goal among them may have been told since*)
      val untold = Unsynchronized.ref ([]: goal list);
      fun set_marks (goal as {told, ...}: goal) marks =
        (told := Untold marks;
         Unsynchronized.change untold (insert (fn (g: goal, g': goal) => #told g = #told g') goal));
      (*the marks of searches around that give-ups have passed to closings of this search*)
      val closing_marks = Unsynchronized.ref ([]: mark list);
      (*the marks of the goals that are still untold, and those passed to closings*)
      fun outer_marks () =
        (! closing_marks @
          maps (fn {told, ...}: goal => (case ! told of Untold marks => marks | Told _ => []))
            (! untold))
        |> distinct (op =);

      (*The run of the solver of the call on a subgoal with in_force hypotheses in force, in a
        situation of this search: what it gave.  Where a search inside it gave up it gave none,
        and the subgoal stays open.  The marks of this search in that give-up are dropped:
        they can only name the goal whose steps are made, and a condition that needs that goal
        is circular on every branch.  Its marks of searches around are kept*)
      fun solve situation in_force subgoal =
        run_solver closing closing_goals (Lazy.force simpsets) (inside situation)
          (in_force, subgoal)
        handle GIVE_UP marks =>
          (Unsynchronized.change closing_marks (union (op =) (#2 (split_marks marks)));
           Gave NONE);
      (*of a subgoal with the number of its hypotheses in force, by this search: what its
        latest run gave.  Subgoals that differ in the names of bound variables are one*)
      val simplified = Unsynchronized.ref (Subgoals.empty: memo Subgoals.table);
      (*A subgoal with the number of its hypotheses in force, closed in a situation of this
        search: its theorem, and how; else how, where its run reached a bound.  A theorem is
        taken wherever the subgoal comes again.  A run that gave none is taken only where a new
        run would read what it read: in its situation, and with the table of the call that it
        started from; elsewhere the solver runs again*)
      fun close_subgoal (situation as {dist, steps, under_way}: goal Kernel.situation)
          (key as (in_force, subgoal)) =
        let
          val at = (dist, steps, map #2 under_way);
          val table = ! proved;
          fun result (Closed (th, name)) = (SOME th, SOME (Solved name))
            | result (Open {bound, ...}) = (NONE, Option.map Bound bound);
          fun open_at bound = Open {at = at, proved = table, bound = bound};
          fun run () =
            let
              val memo =
                (case solve situation in_force subgoal of
                  Gave (SOME th) => Closed (th, Simplifier.solver_name (#solver closing))
                | Gave NONE => open_at NONE
                | Reached bound => open_at (SOME bound));
            in Unsynchronized.change simplified (Subgoals.update (key, memo)); result memo end;
        in
          (case Subgoals.lookup (! simplified) key of
            SOME (memo as Closed _) => result memo
          | SOME (memo as Open {at = at', proved = table', ...}) =>
              if at' = at andalso pointer_eq (table', table) then result memo else run ()
          | NONE => run ())
        end;
      (*the subgoal of c, in beta-eta normal form, under the hypotheses in force around it:
        H1 ==> ... ==> Hn ==> c at the parameters of around*)
      fun close_prop situation (around: wrapper) c =
        let
          val subgoal = Intro.under around c;
          val (th, how) = close_subgoal situation (length (#hyps around), subgoal);
        in
          (Option.map (at_params (Thm.cterm_of ctxt) around) th, Option.map (pair subgoal) how)
        end;
      (*A condition as a rule leaves it, with the equation to what the selector Simpset makes
        of it, where that differs: closed in a situation of this search under the hypotheses in
        force around it, where that can be done.  What the closing takes is the condition as
        the selector Simpset leaves it; True needs no closing*)
      fun closed situation around cond selected : cond =
        let
          val target = (case selected of SOME eq => Thm.term_of (Thm.rhs_of eq) | NONE => cond);
          val (th, how) =
            if is_true target then (NONE, NONE) else close_prop situation around target;
        in
          {cond = cond, simp = Option.map Lazy.value selected, closed = th, how = how,
           around = around}
        end;

      (*a condition as it is given to the user, made in a situation of this search: as the
        selector Simpset leaves it, closed under the same hypotheses where that can be done;
        where it stays open, the latest attempt that reached a bound says so*)
      fun read situation (c as {cond, how, around, ...}: cond) : cond =
        if holds c then c
        else
          let
            val c' = closed situation around cond (selector_equation (inside situation) cond);
          in
            if holds c' orelse is_some (#how c') then c'
            else {cond = cond, simp = #simp c', closed = NONE, how = how, around = around}
          end;

      (*A goal is told when a branch takes it up, once; that counts as one goal of the call,
        before any work on it: where a counter of goals refuses it, STOP.
        - A search that its form starts gives up.  Where goals of this search are among its
          marks, the branch waits for the innermost of them, and the goal is told again
          later; else the goal cannot be told here.
        - Another search of the call has proved the form where no more was assumed than here:
          that theorem is taken.
        - Else, where the form is under way around this search, the goal cannot be told here.
        Once the form is known, so are the hypotheses in force at the goal*)
      fun tell (situation: goal Kernel.situation) (goal as {prop, told, ...}: goal) =
        (case ! told of
          Told told' => told'
        | Untold _ =>
            let
              val _ = Goal_Count.step ctxt;
              val form =
                the (Intro.form_of_goal (inside situation) prop)
                handle GIVE_UP marks =>
                  let val (own, outer) = split_marks marks in
                    set_marks goal outer;
                    (case
                      find_first (fn (_, key) => member (op =) (map #2 own) key)
                        (#under_way situation)
                     of
                      SOME (_, key) => raise Kernel.WAIT key
                    | NONE => raise Kernel.ASIDE)
                  end;
              val form_prop = Intro.form_prop form;
              val outside =
                Termtab.lookup_list (! proved) form_prop
                |> get_first (fn {prems, by, thm}: proved =>
                  if by <> id andalso subset (op aconv) (prems, local_prems) then SOME thm
                  else NONE);
              val _ =
                if is_some outside then ()
                else
                  (case
                    levels |> maps (fn {id, under_way, ...}: level =>
                      (case AList.lookup (op aconv) under_way form_prop of
                        SOME key => [(id, key)]
                      | NONE => []))
                   of
                    [] => ()
                  | marks => (set_marks goal marks; raise Kernel.ASIDE));
              val result =
                {form = form, outside = outside,
                 around = stands_under thy (#outer goal) (#wrapper goal) form_prop};
            in told := Told result; result end);

      (*The key terms, each with its key, a number.  served: for each form, the goals solved
        without conditions, each with the hypotheses in force at it, those that its solution
        uses, made when first needed, and its key.  A goal of a new key term that is not taken
        as proved is given the key of one of them whose solution uses only what is in force at
        it (its hypotheses are tested first: the uses are among them): solved already, that key
        is not entered again*)
      val keys = Unsynchronized.ref (Keys.empty: int Keys.table);
      val key_count = Unsynchronized.ref 0;
      val served =
        Unsynchronized.ref (Termtab.empty: (term list * term list lazy * int) list Termtab.table);
      fun key situation goal =
        let
          val told = tell situation goal;
          val k = key_term told;
        in
          (case Keys.lookup (! keys) k of
            SOME n => n
          | NONE =>
              let
                val hyps = #hyps (#around told);
                val by_served =
                  if is_some (#outside told) then NONE
                  else
                    Termtab.lookup_list (! served) (Intro.form_prop (#form told))
                    |> get_first (fn (hyps', used', n) =>
                      if subset (op aconv) (hyps', hyps) orelse
                        subset (op aconv) (Lazy.force used', hyps)
                      then SOME n
                      else NONE);
                val n =
                  (case by_served of
                    SOME n => n
                  | NONE => Unsynchronized.change_result key_count (fn n => (n, n + 1)));
              in keys := Keys.update (k, n) (! keys); n end)
        end;

      (*A goal of this search solved without conditions serves the goals of its form at which
        what its solution uses is in force.  It is proved for the call where no hypothesis but
        the premises in force at the start of this search is in force at it, unless one of its
        form is, where no more was assumed than here*)
      fun solved goal solutions =
        let
          val told = told_of goal;
          val form_prop = Intro.form_prop (#form told);
          val hyps = #hyps (#around told);
          val n = the (Keys.lookup (! keys) (key_term told));
          val _ =
            Unsynchronized.change served
              (Termtab.cons_list
                (form_prop, (hyps, Lazy.lazy (fn () => uses hyps (solutions ())), n)));
        in
          if not (subset (op aconv) (hyps, local_prems)) orelse
            exists (fn {prems, ...}: proved => subset (op aconv) (prems, local_prems))
              (Termtab.lookup_list (! proved) form_prop)
          then ()
          else
            Unsynchronized.change proved (Termtab.map_default (form_prop, []) (fn entries =>
              entries @
               [{prems = local_prems, by = id,
                 thm = Lazy.lazy (fn () =>
                  prove ctxt
                   {derivation =
                      Intro.Goal
                       {goal = form_prop, form = NONE,
                        solutions = map solution_of (solutions ())},
                    closed = []})}]))
        end;

      val names =
        Unsynchronized.ref
          (Variable.names_of (fold Variable.declare_term (prop :: local_prems) ctxt));
      (*a search inside another one goes on from the goal that started it, one step further*)
      val (start_dist, start_steps) =
        (case levels of {dist, steps, ...} :: _ => (dist, steps + 1) | [] => (0, 0));
      val distance_bound = Config.get ctxt max_search_distance;
      val max_solutions = Config.get ctxt max_solution_number;
      (*a search that gives up while the selector Simpset rewrites a condition of this one goes
        through this one, with the marks of this one.  The top goal stands under the premises
        in force here, with no wrapper of its own*)
      val found =
        if is_some around andalso start_dist + start_steps >= distance_bound then
          Kernel.Failed Kernel.No_Plan
        else
          Kernel.search
           {key = key,
            steps =
              steps (fn situation => fn w => fn cond => closed situation w cond NONE) ctxt names,
            solved = solved, simplify = read, as_written = I, reading = reading #wrapper}
           {max_search_distance = distance_bound, max_leaps = leaps,
            max_solution_number = max_solutions, unconditional = unconditional}
           {goal = goal_of {params = [], hyps = local_prems} no_wrapper prop, dist = start_dist,
            steps = start_steps}
          handle GIVE_UP marks => raise GIVE_UP (union (op =) (outer_marks ()) marks);
      (*A condition of the result that joins solutions has had no run of the solver, as its
        steps had only the conditions that it joins.  It is closed like them, with nothing under
        way: its subgoal is its proposition for the user under the premises in force here; of
        the premises of that in HHF normal form those and the hypotheses of its wrappers are in
        force.  Else what became of the subgoal.  It stays as written where a counter of goals
        stops its closing*)
      fun close_joined lit =
        let
          fun joins (Kernel.Under (_, lit')) = joins lit'
            | joins (Kernel.Or _) = true
            | joins (Kernel.Cond _) = false;
          fun wrapped (Kernel.Under ({hyps, ...}: wrapper, lit')) = length hyps + wrapped lit'
            | wrapped _ = 0;
        in
          if joins lit then
            let
              val subgoal = Logic.list_implies (local_prems, literal_prop lit);
              val (th, how) =
                close_subgoal {dist = start_dist, steps = start_steps, under_way = []}
                  (length local_prems + wrapped lit, subgoal)
                handle Kernel.STOP => (NONE, NONE);
            in (th, Option.map (pair subgoal) how) end
          else (NONE, NONE)
        end;
      (*without a solution free of conditions, a search gives up where goals under way around
        it have kept goals of it untold or conditions of it open*)
      fun unless_untold result =
        (case outer_marks () of [] => result | marks => raise GIVE_UP marks);
      val result =
        (case unless_stopped found of
          Kernel.Found {derivation, conditions, distance, ...} =>
            let val joined = unless_stopped (map close_joined conditions) in
              if is_none around then
                trace_conditions ctxt {steps = #bound closing, goals = closing_goals} derivation
                  (map_filter #2 joined)
              else ();
              Intro.Found
               {value = {derivation = derivation_of derivation, closed = map_filter #1 joined},
                (*nothing was to be collected at the distance 0, nor where one solution is
                  all that is wanted*)
                cut_short = out_of_goals () andalso distance > 0 andalso max_solutions > 1}
              |> exists (is_none o #1) joined ? unless_untold
            end
        | Kernel.Failed _ =>
            if out_of_goals () then Intro.Failed Intro.Stopped
            else unless_untold (Intro.Failed Intro.No_Plan));
    in
      (result,
        {keys = ! key_count, goals = the_default 0 (Goal_Count.count ctxt0) - goals_before})
    end;

(*A search in a context without Around is the outermost search of a call: the goals of the call
  count on a counter of its own, within concept_fact_goal_limit, and on no counter of its
  context; a search inside the call counts on the counters of its context*)
fun run args ctxt0 prop =
  if is_none (Intro.dest_fact (Proof_Context.theory_of ctxt0) prop) then
    (Intro.Failed Intro.Not_Concept_Goal, {keys = 0, goals = 0})
  else if is_some (Around.get ctxt0) then searched args ctxt0 prop
  else
    Goal_Count.counting (Config.get ctxt0 goal_limit) (fn ctxt => searched args ctxt prop)
      (Goal_Count.uncounted ctxt0)
    |> #1 |> Exn.release;

(*max_distance: the greatest effective distance of a solution; else that of the option
  concept_fact_max_leaps, which is the least one not allowed.  closing: how the conditions are
  closed, unless the search is inside another one, whose closing it follows*)
fun search_with_counts {max_distance, closing} ctxt prop =
  run
   {max_leaps = (case max_distance of SOME n => n + 1 | NONE => Config.get ctxt max_leaps),
    unconditional = false, closing = closing} ctxt prop;

fun search args ctxt prop = #1 (search_with_counts args ctxt prop);

fun search_unconditional closing ctxt prop =
  (case #1 (run {max_leaps = 1, unconditional = true, closing = closing} ctxt prop) of
    Intro.Found {value, ...} => SOME value
  | Intro.Failed _ => NONE);

(*for tests: the subgoal of a condition c of the top goal of a search that starts in ctxt, and
  what the run of the solver of the closing gives on it; outside any search, so as a search
  makes them only where the run starts none*)
fun closing_run_for_tests closing ctxt c =
  let
    val hyps = local_prems_of ctxt;
    val subgoal = Intro.under {params = [], hyps = hyps} c;
    val goals = Config.get ctxt condition_solver_goal_limit;
  in
    (subgoal,
      (case run_solver closing goals (call_simpsets ctxt) ctxt (length hyps, subgoal) of
        Gave result => SOME result
      | Reached _ => NONE))
  end;

end;
