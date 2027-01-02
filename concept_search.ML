(*  Title:      concept_search.ML

The search of concept_fact.

The kernel knows goals only by what a problem tells of them: the key of a goal as it is solved,
and the steps that apply to it.  A step is a rule on the goal: a premise of it is a goal again, at
the distance of the goal or a leap further, or a condition that is left to the user.  The
effective distance of a solution adds, for every step that leaves conditions, the distance of its
goal and its leap.  The search takes the solutions of least effective distance: all of them, as
far as the number of solutions allows and until they leave no condition as conditions are given
to the user; the solutions of one goal are alternatives.  A first solution that leaves no
condition ends the search: none can ask less.

A solution contains another solution of its goal where its step has every condition of that
one, and every goal of that one that leaves conditions, closed by the same entry: it asks for
all that the other asks for.  A solution that contains an admitted solution of its entry (the
first solution, or one admitted to the result after it) is no alternative: it is not recorded,
and a branch that can only end in such solutions is not taken further.  While that branch is
the one solving a goal, it is set aside, until the goal is waited for or solved.

Branches are taken from a queue by effective distance, then by the number of steps that leave
conditions, then by the number of steps, then by age.  Two kinds of branches without steps that
leave conditions go before all others: where a goal is solved for now, by a step whose conditions
are not yet tried or that rests on such a solution, the branches with a goal that could not be
told while it was under way; then, where a goal is solved again after its solution was taken back,
those that had gone on with it.  A table has every goal at its distance, one that must be solved
without conditions once for all distances: being solved, with the branches that wait for it, or
solved, with its first solution and the solutions recorded after it, which tie with it.  A goal
solved without conditions serves at every distance.  A recorded solution enters the result once
its goal is in the result; the result is then evaluated again, unless the conditions of the
solution outside every disjunction and wrapper show that it says no more than an admitted solution
of its entry.  An evaluation leaves out each solution that entered without one and still says no
more than another admitted solution of its entry.  The search gives the result as it was last
evaluated: the solutions that entered since say no more than another solution of their goal.

A premise may stand under a wrapper: parameters and hypotheses around its goal.  What a
solution leaves stands under the wrapper.  The key is the problem's.  In the steps of one goal,
premises of one key leave what says the same there, whatever wrapper each stands under:
containment relies on it.

What a problem tells of a goal, makes of its steps or makes of a condition may take a search of
its own: the kernel tells it the situation, for that search to go on from.  The key of a goal is
asked for when a branch takes the goal up, and the branch may have to wait for a goal under way
on it.  The steps of a goal are made once for its entry in the table, at the distance and the
number of steps of the branch that first enters it, and serve every branch that comes to it.
*)

signature CONCEPT_SEARCH_KERNEL =
sig
  datatype ('a, 'c) premise = Subgoal of 'a | Condition of 'c
  type ('g, 'r, 'c) step =
   {rule: 'r, premises: ('g * bool, 'c) premise list, leap: int,
    tried: ('r * 'c list) lazy option, after_unconditional: bool}
  datatype ('w, 's) literal =
      Cond of 's
    | Or of ('w, 's) literal list list
    | Under of 'w * ('w, 's) literal
  type ('g, 'w, 's) reading =
   {wrapper: 'g -> 'w option, trivial: 's -> bool, same: 's * 's -> bool,
    at_wrapper: 'w * ('w * ('w, 's) literal) -> ('w, 's) literal option}
  val literal_eq: bool -> ('g, 'w, 's) reading -> ('w, 's) literal * ('w, 's) literal -> bool
  type ('g, 'r, 's) solution = {rule: 'r, premises: ('g * int, 's) premise list}
  type ('g, 'r, 's) derivation =
   {top: int, goals: {goal: 'g, solutions: ('g, 'r, 's) solution list} Inttab.table}
  type 'g situation =
   {dist: int, steps: int, under_way: ('g * (int * int)) list,
    register: (unit -> bool) -> unit -> bool}
  exception STOP
  exception WAIT of int * int
  exception ASIDE
  datatype judgment = Depth of int | Leaps
  type ('g, 'w, 'r, 'c, 's) problem =
   {key: 'g situation -> 'g -> int, steps: 'g situation -> 'g -> ('g, 'r, 'c) step list,
    solved: 'g -> (unit -> ('g, 'r, 's) derivation) -> unit,
    simplify: 'g situation -> 'c -> 's, as_written: 'c -> 's,
    reading: ('g, 'w, 's) reading, judged: judgment -> unit, trace: bool,
    unconditional: 'g -> bool}
  type limits = {max_search_distance: int, max_leaps: int, max_solution_number: int}
  val clean_conj: ('g, 'w, 's) reading -> ('w, 's) literal list -> ('w, 's) literal list ->
    ('w, 's) literal list
  val count: ('w, 's) literal list -> int
  val fold_premises: (('g * int, 's) premise -> 'a -> 'a) -> ('g, 'r, 's) derivation -> 'a -> 'a
  val conditions: ('g, 'w, 's) reading -> ('g, 'r, 's) derivation -> ('w, 's) literal list
  type ('g, 'r) unproved = {goal: 'g, needs: {rule: 'r, premise: 'g} list}
  datatype ('g, 'r) failure =
      No_Plan of {cut: int option, unproved: ('g, 'r) unproved list}
    | Stopped
  datatype ('g, 'w, 'r, 's) result =
      Found of
       {derivation: ('g, 'r, 's) derivation, conditions: ('w, 's) literal list, distance: int,
        count: int, cut_short: bool}
    | Failed of ('g, 'r) failure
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
  the goal of the rule, or a condition, which may have been read already.  tried: the trying of
  a step with a condition that does not hold as written, run where the search must know its
  outcome, at most once: the rule at the values that it makes, and the conditions by position,
  closed in order up to the first that stays open.  after_unconditional: the branch of the step
  comes after every branch at its effective distance that has no more steps that leave
  conditions: up to the Done item of the goal of the step it counts one such step more in the
  order of the queue, not in the numbers of the table, which the Done item takes from the
  frames (CONCEPT_SKELETON_MATCHING_PLAN.md 2.3)*)
type ('g, 'r, 'c) step =
 {rule: 'r, premises: ('g * bool, 'c) premise list, leap: int,
  tried: ('r * 'c list) lazy option, after_unconditional: bool};

(*A conjunction is a list of literals, none twice; the empty one is true.  A disjunction has
  two branches or more, each a conjunction.  Under: a literal under a wrapper; a conjunction
  under a wrapper is its literals, each under the wrapper*)
datatype ('w, 's) literal =
    Cond of 's
  | Or of ('w, 's) literal list list
  | Under of 'w * ('w, 's) literal;

(*how the conditions that a derivation leaves are read.  wrapper: the one under which a goal
  stands as a premise, asked only where the goal leaves something; trivial: a condition that
  holds as it stands; same: two conditions that say the same; a condition says the same
  wherever it stands, under a wrapper or not; at_wrapper (w, (w', l)): the literal l under w'
  as it reads under w, where the two then say the same up to the names of what they bind;
  else none*)
type ('g, 'w, 's) reading =
 {wrapper: 'g -> 'w option, trivial: 's -> bool, same: 's * 's -> bool,
  at_wrapper: 'w * ('w * ('w, 's) literal) -> ('w, 's) literal option};

(*a solution of a goal in a derivation: a rule with its goals, each with its number, and with
  its conditions*)
type ('g, 'r, 's) solution = {rule: 'r, premises: ('g * int, 's) premise list};

(*what a search finds of the goal of number top: this goal and those that it needs, each with
  its solutions, alternatives of one another.  A number is higher than those of the goals that
  its solutions need.  What the search has made of a goal at one place has one number, however
  many premises use it; a goal that it has made anew at other places has a number for each*)
type ('g, 'r, 's) derivation =
 {top: int, goals: {goal: 'g, solutions: ('g, 'r, 's) solution list} Inttab.table};

(*where the search stands when it asks for the key of a goal, for the steps of a goal, or for a
  condition as it is given to the user.  dist, steps: of that goal, or of the goal whose
  solution leaves the condition; under_way: goals that are being solved, each with its entry:
  for a key, those on the branch of the goal; for steps, the goal and, while it is unsolved, the
  top goal, both under way on every branch while they are made; for a condition, none.
  register: called where a mark of a search around arises in this situation, with what says
  whether the mark is still read; it gives what says, when the search ends, whether the mark
  counts*)
type 'g situation =
 {dist: int, steps: int, under_way: ('g * (int * int)) list,
  register: (unit -> bool) -> unit -> bool};

(*what the functions of a problem may raise.  STOP: the search ends with what it has; WAIT, from
  key only: the goal cannot be told before the entry is solved, which is one of under_way; the
  goal is told again when its branch is taken up; ASIDE, from key only: the goal cannot be told
  in this search, and the branch is dropped (not set aside: it does not come back)*)
exception STOP = Concept_Type.STOP;
exception WAIT of int * int;
exception ASIDE;

(*what the search judges by its limits as it applies a step: one with goals, by
  max_search_distance, at the distance and the number of steps of its goal added up; one that
  leaves a condition, by max_leaps*)
datatype judgment = Depth of int | Leaps;

(*key: goals of one key are one goal to the table, and in the steps of one goal the premises of
  one key leave what says the same there; steps: of a goal, where a branch first enters it, in
  the order in which they are tried; solved: called when a goal is first solved without
  conditions, with what gives its derivation then and later;
  simplify: of a condition as a rule leaves it, the condition as it is given to the user;
  as_written: the same without any work; judged: told each judgment as it is made; trace:
  whether a search that finds no plan hands out the goals that stayed unproved; unconditional:
  a goal that must be solved without conditions; goals of one key agree in it as long as solved
  has not been called for one of them.  key, steps and simplify are told the situation.  A step
  leaves a condition where it has one that does not hold as written, or, where it has a trying,
  one that the trying leaves open*)
type ('g, 'w, 'r, 'c, 's) problem =
 {key: 'g situation -> 'g -> int, steps: 'g situation -> 'g -> ('g, 'r, 'c) step list,
  solved: 'g -> (unit -> ('g, 'r, 's) derivation) -> unit,
  simplify: 'g situation -> 'c -> 's, as_written: 'c -> 's,
  reading: ('g, 'w, 's) reading, judged: judgment -> unit, trace: bool,
  unconditional: 'g -> bool};

(*max_search_distance: no step with premises on a goal whose distance and number of steps add
  up to it; max_leaps: no branch of this effective distance; max_solution_number: of the
  solutions of the result, as its conditions show them*)
type limits = {max_search_distance: int, max_leaps: int, max_solution_number: int};



(** conditions **)

(*two literals that say the same: the alternatives of a disjunction and the conditions of an
  alternative in any order, each once or more often; written: also written the same, one by
  one*)
fun literal_eq written ({same, at_wrapper, ...}: ('g, 'w, 's) reading) =
  let
    fun lists eq = if written then eq_list eq else eq_set eq;
    fun eq (Cond a, Cond b) = same (a, b)
      | eq (Or bs, Or cs) = lists (lists eq) (bs, cs)
      | eq (Under (w, a), Under (w', b)) =
          (case at_wrapper (w, (w', b)) of SOME b' => eq (a, b') | NONE => false)
      | eq _ = false;
  in eq end;

fun same_literal reading = literal_eq false reading;

(*xs, then what ys has more*)
fun join eq xs ys = xs @ subtract eq xs (distinct eq ys);

(*the branches that have no other branch as a part: A or (A and B) is A*)
fun absorb eq conjs =
  conjs |> filter_out (fn b =>
    exists (fn c => subset eq (c, b) andalso not (subset eq (b, c))) conjs);

(*A conjunction and a disjunction made simpler, by steps that keep what they say, until no step
  applies; ctx and outer: the literals that hold around them.  A literal that holds around is
  dropped, and so is a disjunction that a disjunction around implies: each branch of that one
  has a branch of it as a part.  Under a wrapper, what holds around the wrapper holds, and what
  holds around it under the same wrapper.  A branch with another branch as a
  part is dropped, so a true branch leaves the disjunction true; then a disjunction that is a
  branch becomes its branches; what all branches have is taken out of the disjunction*)
fun clean_conj (reading as {at_wrapper, ...}: ('g, 'w, 's) reading) ctx lits =
  let
    val eq = same_literal reading;
    fun inside w =
      map_filter (fn Under (w', l) => at_wrapper (w, (w', l)) | _ => NONE);
    fun normal lits = subtract eq ctx (distinct eq lits);
    fun pass [] lits changed = (lits, changed)
      | pass (d :: todo) lits changed =
          if member eq lits d then
            let
              val around = join eq ctx (remove eq d lits);
              fun implied branches =
                around |> exists (fn Or others =>
                    others |> forall (fn e => branches |> exists (fn b => subset eq (b, e)))
                  | _ => false);
              val replacement =
                (case d of
                  Or branches => if implied branches then [] else clean_or reading around branches
                | Under (w, l) =>
                    map (fn l' => Under (w, l'))
                      (clean_conj reading (join eq around (inside w around)) [l])
                | Cond _ => [d]);
            in
              (*one alternative twice is the same disjunction, and yet to be replaced*)
              if eq_list (literal_eq true reading) (replacement, [d]) then pass todo lits changed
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

(*what the solutions of a goal leave, alternatives of one another: each what its premises leave
  in their order, a goal what is given for it, a condition itself*)
fun leave (reading as {trivial, ...}: ('g, 'w, 's) reading) sols =
  let
    val eq = same_literal reading;
    fun left (Subgoal conj) = conj
      | left (Condition c) = if trivial c then [] else [Cond c];
    fun solution premises = fold (fn premise => fn conj => join eq conj (left premise)) premises [];
  in
    (case map solution sols of
      [conj] => conj
    | conjs => if forall null conjs then [] else [Or conjs])
  end;

(*what a goal leaves where it stands, under its wrapper, from what its solutions leave*)
fun under_wrapper ({wrapper, ...}: ('g, 'w, 's) reading) (goal, conj) =
  if null conj then []
  else (case wrapper goal of SOME w => map (fn l => Under (w, l)) conj | NONE => conj);



(** the search **)

(*f on the premises of a derivation in their order: a premise that is a goal is followed by those
  of the solutions of the goal, once for each number, at the first premise that has it*)
fun fold_premises f ({top, goals}: ('g, 'r, 's) derivation) =
  let
    fun goal n (seen, x) =
      if Inttab.defined seen n then (seen, x)
      else
        let val {solutions, ...} = the (Inttab.lookup goals n)
        in fold (fold premise o #premises) solutions (Inttab.insert_set n seen, x) end
    and premise p =
      apsnd (f p) #> (case p of Subgoal (_, n) => goal n | Condition _ => I);
  in fn x => #2 (goal top (Inttab.empty, x)) end;

(*the conditions that a derivation leaves, made simpler*)
fun conditions reading ({top, goals}: ('g, 'r, 's) derivation) =
  let
    fun left made (goal, n) = under_wrapper reading (goal, the (Inttab.lookup made n));
    fun make (n, {goal = _, solutions}) made =
      Inttab.update
        (n, leave reading (map (map (map_premise (left made) I) o #premises) solutions)) made;
    val made = Inttab.build (Inttab.fold make goals);
  in clean reading (left made (#goal (the (Inttab.lookup goals top)), top)) end;

(*An entry that a search without a plan reached, from the top goal down along the proposals of
  entries that stayed unsolved: its goal, and the premises that steps on it proposed, each with
  the rule of its step, where the entry that the proposal points to (the premise's own, or the
  one its branch waits in) has a goal solved at no distance*)
type ('g, 'r) unproved = {goal: 'g, needs: {rule: 'r, premise: 'g} list};

(*No_Plan: no solution; cut, the least effective distance of a branch that max_leaps cut, if
  one was; unproved, where the problem asks for them, the entries reached, in preorder.
  Stopped: STOP ended the search before its first solution*)
datatype ('g, 'r) failure =
    No_Plan of {cut: int option, unproved: ('g, 'r) unproved list}
  | Stopped;

(*cut_short: STOP ended the search after its first solution*)
datatype ('g, 'w, 'r, 's) result =
    Found of
     {derivation: ('g, 'r, 's) derivation, conditions: ('w, 's) literal list, distance: int,
      count: int, cut_short: bool}
  | Failed of ('g, 'r) failure;

(*the key of an entry: that of its goal, with the distance of the goal, or with 0 where the goal
  must be solved without conditions (entry_key)*)
structure Keytab = Table(type key = int * int val ord = prod_ord int_ord int_ord);

(*the branches waiting, by effective distance, steps that leave conditions, steps, age; ~2 or ~1
  in the place of the steps for one that goes first (push_first)*)
structure Queue = Table(type key = int list val ord = dict_ord int_ord);

(*what a branch has to do next: a goal; or the end of the solution of a goal, with the three
  numbers of the branch when it began.  again: the goal has made the branch wait by WAIT, and
  the problem counts on being told it again*)
datatype 'g item =
    Todo of {goal: 'g, dist: int, steps: int, again: bool}
  | Done of {key: int * int, goal: 'g, eff: int, ncond: int, nrules: int};

(*a step under way on a goal at dist after steps, with its goals closed so far, the latest
  first: each with the entry that closes it; its leap, and its trying while its outcome is not
  in the frame*)
type ('g, 'r, 'c) frame =
 {rule: 'r, premises: ('g * bool, 'c) premise list, closed: ('g * (int * int)) list,
  dist: int, steps: int, leap: int, tried: ('r * 'c list) lazy option};

(*the three numbers of a branch: its effective distance, its steps that leave conditions, its
  steps; frames: the innermost first*)
type ('g, 'r, 'c) branch =
 {eff: int, ncond: int, nrules: int, items: 'g item list, frames: ('g, 'r, 'c) frame list};

(*a condition of a solution of a goal at dist after steps: as its rule leaves it, and as it
  is given to the user once that has been made*)
type ('c, 's) cell = {raw: 'c, dist: int, steps: int, simplified: 's option Unsynchronized.ref};

(*what becomes of a branch before it takes up its next goal: it goes on; it is dropped; it is
  parked: where the option is an entry, it waits in that one, and it is set aside under these
  entries*)
datatype course = Go_On | Drop | Park of (int * int) option * (int * int) list;

(*a solution of a goal: a step with what closes each of its goals*)
type ('g, 'r, 'c, 's) alt =
 {rule: 'r, premises: ('g * (int * int), ('c, 's) cell) premise list};

(*A branch that is parked, with whether it has come back: it comes back once, whichever list
  lets it go first (a waiting cell; not the cell of a condition)*)
type ('g, 'r, 'c) waiting_cell = ('g, 'r, 'c) branch * bool Unsynchronized.ref;

(*An entry: a goal at a distance, or a goal that must be solved without conditions, for all
  distances.  solved: the three numbers of its first solution; alts: the first solution, then the
  recorded ones; waiting: the cells of branches that need the entry before they can go on, the
  latest first; one that has come back no longer counts, and stays until the next first solution
  empties the list.  twin: of an entry whose first solution rests on a trying not yet run, or on
  such an entry, the branch that recorded it, as it stood at its Done item.  An entry is being
  solved without a solution, provisional with a solution and a twin, settled with a solution and
  no twin*)
type ('g, 'r, 'c, 's) entry =
 {solved: (int * int * int) option, alts: ('g, 'r, 'c, 's) alt list,
  waiting: ('g, 'r, 'c) waiting_cell list, twin: ('g, 'r, 'c) branch option};

(*what is known of the trying of a frame without running it: it has none; it has not run; its
  outcome*)
datatype ('r, 'c) known = No_Trying | Untried of ('r * 'c list) lazy | Known of 'r * 'c list;

fun trying_of ({tried, ...}: ('g, 'r, 'c) frame) =
  (case tried of
    NONE => No_Trying
  | SOME t => (case Lazy.peek t of NONE => Untried t | SOME r => Known (Exn.release r)));

(*what a check or a confirmation finds: it holds; a trying in it stays open; it rests on an
  entry that is being solved*)
datatype verdict = Valid | Void | Pending;

(*what stops a branch at a Done item, the first that holds of S1 to S4: the trying of its step
  is known open where the goal must be solved without conditions; the entry is settled and the
  branch can only end; the entry is provisional; a goal of its step was closed by an entry that
  is being solved again*)
datatype stop = Not_Stopped | Void_Step | Ends | Prov_Entry | Wait_In of int * int;

(*the search for a top goal of the key top_id*)
fun search_told (problem: ('g, 'w, 'r, 'c, 's) problem) (limits: limits)
    {goal = top, dist = top_dist, steps = top_steps} top_id =
  let
    val {key = key_of, steps = steps_of, solved = on_solved, simplify, as_written, reading,
      judged, trace, unconditional} = problem;
    val trivial = #trivial reading;
    fun holds_all conds = forall (trivial o as_written) conds;
    val {max_search_distance, max_leaps, max_solution_number} = limits;
    (*the key of the entry of a goal.  One that must be solved without conditions has one entry
      for all distances, as no solution of it has a condition that a distance would make dearer;
      max_search_distance judges its steps at the distance and the number of steps of the branch
      that came first, for a later and nearer branch too*)
    fun entry_key goal id dist = (id, if unconditional goal then 0 else dist);
    val top_key = entry_key top top_id top_dist;


    (* the queue *)

    val queue = Unsynchronized.ref (Queue.empty: ('g, 'r, 'c) branch Queue.table);
    val age = Unsynchronized.ref 0;
    fun push_at place (b as {eff, ncond, ...}: ('g, 'r, 'c) branch) =
      Unsynchronized.change queue
        (Queue.update ([eff, ncond, place, Unsynchronized.inc age], b));
    fun push b = push_at (#nrules b) b;
    (*a branch without steps that leave conditions goes before every other, by place, ~2 or ~1;
      one that has such a step keeps its place, since among solutions that tie the steps decide
      which alternative the user gets first*)
    fun push_first place b = push_at (if #ncond b = 0 then place else #nrules b) b;


    (* the table *)

    val table = Unsynchronized.ref (Keytab.empty: ('g, 'r, 'c, 's) entry Keytab.table);
    (*the goals solved without conditions, each with the entry that solved it first: that entry
      serves the goal at every distance.  Nothing below it leaves a condition, and no tie is
      recorded there: a premise closed by it adds nothing to the conditions and nothing to
      judge*)
    val unconditional_keys = Unsynchronized.ref (Inttab.empty: (int * int) Inttab.table);
    fun the_entry key = the (Keytab.lookup (! table) key);
    fun solved key = is_some (#solved (the_entry key));
    fun provisional key = is_some (#twin (the_entry key));
    fun settled key = solved key andalso not (provisional key);
    fun map_entry key f = Unsynchronized.change table (Keytab.map_entry key f);
    (*the cells of branches set aside, under each of the entries that they were solving, the
      latest first: a branch comes back when the first of these entries is waited for or changes
      its state*)
    val aside = Unsynchronized.ref (Keytab.empty: ('g, 'r, 'c) waiting_cell list Keytab.table);
    (*of each entry that has been provisional, the entries recorded provisional since it was last
      solved, by a solution that closed a goal with it, the latest first; one that was taken back
      and solved again may rest on other entries now.  An entry being solved that is here was
      taken back*)
    val resting = Unsynchronized.ref (Keytab.empty: (int * int) list Keytab.table);
    (*the only place where a parked branch returns to the queue*)
    fun release how (b, back) = if ! back then () else (back := true; how b);
    fun put_back key =
      (case Keytab.lookup (! aside) key of
        SOME cells =>
          (Unsynchronized.change aside (Keytab.delete key); List.app (release push) (rev cells))
      | NONE => ());
    (*a cell that has not come back waits in the entry*)
    fun needed key = exists (fn (_, back) => not (! back)) (#waiting (the_entry key));
    (*One cell for the branch, set aside under each entry of under; where need is an entry, the
      cell also waits in it, which is then put back: no branch waits for a goal whose branches
      are set aside.  A taker released through one of the entries before the one it waits for
      parks again there, with a new cell*)
    fun park need under b =
      let val cell = (b, Unsynchronized.ref false) in
        List.app (fn key => Unsynchronized.change aside (Keytab.cons_list (key, cell))) under;
        need |> Option.app (fn key =>
         (map_entry key (fn {solved, alts, waiting, twin} =>
            {solved = solved, alts = alts, waiting = cell :: waiting, twin = twin});
          put_back key))
      end;

    (*the step of a branch whose first goal is a premise of it: the entry of the goal that the
      step solves (its first Done), the rule, and the premise.  None for the branch of the top
      goal*)
    fun proposal ({items, frames, ...}: ('g, 'r, 'c) branch) =
      (case (items, frames) of
        (Todo {goal, ...} :: items', {rule, ...} :: _) =>
          items' |> get_first
            (fn Done {key, ...} => SOME (key, {rule = rule, premise = goal}) | Todo _ => NONE)
      | _ => NONE);

    (*where the problem asks for the goals that stay unproved: each entry with its goal, and
      each proposal with the entry it points to, as a branch makes an entry or begins to wait
      in one; the latest first*)
    val entered = Unsynchronized.ref ([]: ((int * int) * 'g) list);
    val proposed =
      Unsynchronized.ref ([]: ((int * int) * ({rule: 'r, premise: 'g} * (int * int))) list);
    fun propose target b =
      if trace then
        Option.app (fn (from, need) => Unsynchronized.change proposed (cons (from, (need, target))))
          (proposal b)
      else ();

    (*a branch that waits for a goal under way proposes it*)
    fun wait key b = (propose key b; park (SOME key) [] b);
    fun alt_of ({rule, premises, closed, dist, steps, ...}: ('g, 'r, 'c) frame) =
      let
        fun fill (Subgoal _ :: premises) (closing :: closed) =
              Subgoal closing :: fill premises closed
          | fill (Condition c :: premises) closed =
              Condition
               {raw = c, dist = dist, steps = steps, simplified = Unsynchronized.ref NONE} ::
                fill premises closed
          | fill _ _ = [];
      in {rule = rule, premises = fill premises (rev closed)}: ('g, 'r, 'c, 's) alt end;
    fun close closing
          (({rule, premises, closed, dist, steps, leap, tried}: ('g, 'r, 'c) frame) :: frames) =
          {rule = rule, premises = premises, closed = closing :: closed, dist = dist,
           steps = steps, leap = leap, tried = tried} :: frames
      | close _ [] = [];
    (*the goals that are being solved on a branch that still has these items to do, and are
      solved at no distance: one solved without conditions serves here too.  A provisional
      entry is solved*)
    fun under_way items =
      items |> map_filter (fn Done {key, goal, ...} =>
          if solved key orelse Inttab.defined (! unconditional_keys) (#1 key) then NONE
          else SOME (goal, key)
        | Todo _ => NONE);


    (* what solutions make of a goal *)

    (*the admitted solutions of an entry: its first solution, then the ties admitted to the
      result after it*)
    fun admitted_at admitted key = the_default [0] (Keytab.lookup admitted key);

    (*What the admitted solutions of an entry make of its goal.  make gives it, from the
      solutions, each a rule with its premises; for a premise that is a goal stands what use
      gives, from that goal and what was made of it.  A solution that leads back to an entry
      under way is left out at that place, and so is one with a premise of which nothing is
      left.  Where no entry under way was met, what was made serves the other places too*)
    fun build admitted (make: ('r * ('a, ('c, 's) cell) premise list) list -> 'b)
        (use: 'g * 'b -> 'a) =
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
                        let val (below, dep') = go k (key :: under_way) in
                          (Option.map (fn b => Subgoal (use (g, b)) :: made) below,
                            dep orelse dep')
                        end
                    | premise (Condition c) (SOME made, dep) = (SOME (Condition c :: made), dep)
                    | premise _ none = none;
                  fun alternative i =
                    let val {rule, premises}: ('g, 'r, 'c, 's) alt = nth alts i in
                      fold premise premises (SOME [], false)
                      |>> Option.map (fn made => (rule, rev made))
                    end;
                  val (sols, deps) = split_list (map alternative (admitted_at admitted key));
                  val dep = exists I deps;
                  val made = (case map_filter I sols of [] => NONE | sols => SOME (make sols));
                  val _ =
                    if dep then () else Unsynchronized.change memo (Keytab.update (key, made));
                in (made, dep) end);
      in fn (goal, key) => use (goal, the (#1 (go key []))) end;

    (*a condition as it is given to the user where that has been made, else as written*)
    fun lenient ({raw, simplified, ...}: ('c, 's) cell) =
      (case ! simplified of SOME s => s | NONE => as_written raw);

    (*The derivation that the admitted solutions of an entry make of its goal.  build may also
      make something of a goal for a solution that it then leaves out: only what the goal needs
      is kept, each goal as the first premise with its number writes it*)
    fun derivation admitted goal_at : ('g, 'r, 's) derivation =
      let
        val number = Unsynchronized.ref 0;
        val made = Unsynchronized.ref Inttab.empty;
        fun make sols =
          let
            val n = Unsynchronized.inc number;
            fun solution (rule, premises) =
              {rule = rule, premises = map (map_premise I lenient) premises};
          in Unsynchronized.change made (Inttab.update (n, map solution sols)); n end;
        val (_, top) = build admitted make I goal_at;
        fun keep (goal, n) goals =
          if Inttab.defined goals n then goals
          else
            let val solutions = the (Inttab.lookup (! made) n) in
              Inttab.update (n, {goal = goal, solutions = solutions}) goals
              |> fold (fold (fn Subgoal below => keep below | Condition _ => I) o #premises)
                  solutions
            end;
      in {top = top, goals = Inttab.build (keep (#1 goal_at, top))} end;

    fun situation dist steps under_way register : 'g situation =
      {dist = dist, steps = steps, under_way = under_way, register = register};
    (*a mark that arises where no branch is to be confirmed counts*)
    val stands = K (K true);

    (*a condition as it is given to the user: made when it is first read so*)
    fun strict ({raw, dist, steps, simplified}: ('c, 's) cell) =
      (case ! simplified of
        SOME s => s
      | NONE =>
          let val s = simplify (situation dist steps [] stands) raw
          in simplified := SOME s; s end);


    (* the result *)

    (*the solutions admitted to the result, where they are more than the first*)
    val admitted = Unsynchronized.ref Keytab.empty;
    val in_result = Unsynchronized.ref Keytab.empty;
    (*the result as it was last evaluated: the admitted solutions that it was made of, its
      conditions, and the number of solutions that these show.  The search gives that and
      nothing else; where it is none, the first solution as it is written*)
    val evaluated = Unsynchronized.ref NONE;
    (*the solutions admitted without an evaluation, the latest first*)
    val unevaluated = Unsynchronized.ref ([]: ((int * int) * int) list);
    (*the recorded solutions not yet judged, in the order of recording*)
    val pending = Unsynchronized.ref ([]: ((int * int) * int) list);
    (*the effective distance of the first solution of the top goal*)
    val first = Unsynchronized.ref (NONE: int option);
    (*the least effective distance of a branch that max_leaps cut*)
    val least_cut = Unsynchronized.ref (NONE: int option);
    fun cut d = least_cut := SOME (case ! least_cut of SOME d' => Int.min (d, d') | NONE => d);
    (*nothing more is to enter the result*)
    val stopped = Unsynchronized.ref false;

    (*the conditions of the result, and the number of solutions that they show; read: of a
      condition*)
    fun evaluate read admitted =
      let
        fun make sols =
          leave reading (map (map (map_premise I read) o #2) sols);
        val conj = clean reading (build admitted make (under_wrapper reading) (top, top_key));
      in (conj, count conj) end;

    fun premises_of key i = #premises (nth (#alts (the_entry key)) i);
    (*the first solution of an entry leaves conditions*)
    fun conditional key = #2 (the (#solved (the_entry key))) > 0;

    (*The entries that the admitted solutions use, kept as solutions are admitted: they are only
      added to.  enter: an entry with its admitted solutions; enter_solution: what one solution
      of an entry of the result uses*)
    fun enter key =
      if Keytab.defined (! in_result) key then ()
      else
       (Unsynchronized.change in_result (Keytab.update (key, ()));
        List.app (enter_solution key) (admitted_at (! admitted) key))
    and enter_solution key i =
      List.app (fn Subgoal (_, k) => enter k | Condition _ => ()) (premises_of key i);

    (*The step of the frame contains an admitted solution of the entry: it has each condition
      of that one that does not hold as written, as written, and has closed each goal of that
      one that leaves conditions by the same entry.  Whatever its other goals leave, its
      solution then asks for all that the other asks for.  Once true of a branch, it stays true:
      solutions are only admitted, never taken back, and a step only closes more goals.
      A frame whose trying has not run is read as written.  What is contained so stays contained
      once the trying has run, so that a branch dropped on an untried frame is never dropped
      wrongly: the closing of a condition, at the match and in a trying, fills no selector
      equation, and what same compares is the condition as written; and a variable left by a
      match belongs to that match alone, whose run for values is made once, so that a condition
      written with ?x before the trying does not meet another value of ?x in another frame after
      it.  The other way, a frame contained only once its trying has run, is read again at its
      Done*)
    fun contains key ({premises, closed, ...}: ('g, 'r, 'c) frame) =
      let
        val conditions =
          map_filter (fn Condition c => SOME (as_written c) | Subgoal _ => NONE) premises;
        fun has (Condition ({raw, ...}: ('c, 's) cell)) =
              let val c = as_written raw
              in trivial c orelse exists (fn c' => #same reading (c, c')) conditions end
          | has (Subgoal (_, k)) =
              not (conditional k) orelse exists (fn (_, k') => k' = k) closed;
      in admitted_at (! admitted) key |> exists (forall has o premises_of key) end;


    (*The conditions of the i-th solution of an entry that stand outside every disjunction and
      wrapper, as the admitted solutions of table make them and as they are given to the user:
      its own, and those of each of its goals that has one admitted solution and no wrapper,
      followed down.  whole: only where they are all that the solution leaves.  None where the
      solution leads back to an entry of path*)
    fun outer_conditions table whole =
      let
        fun of_solution path key i =
          fold (fn premise => fn found =>
              (case (premise, found) of
                (_, NONE) => NONE
              | (Condition cell, SOME conds) =>
                  let val c = strict cell in SOME (if trivial c then conds else c :: conds) end
              | (Subgoal (goal, k), SOME conds) =>
                  if not (conditional k) then found
                  else if member (op =) path k then NONE
                  else
                    (case admitted_at table k of
                      [j] =>
                        (case of_solution (k :: path) k j of
                          NONE => NONE
                        | SOME [] => found
                        | SOME conds' =>
                            if is_none (#wrapper reading goal) then SOME (conds' @ conds)
                            else if whole then NONE
                            else found)
                    | _ => if whole then NONE else found)))
            (premises_of key i) (SOME []);
      in fn key => of_solution [key] key end;

    (*The i-th solution of an entry says no more than another admitted solution of its entry in
      table: its conditions outside every disjunction and wrapper have all the conditions of such
      a solution that leaves nothing else.  No walk reads the admitted solutions of the entry
      itself, so whether i is among them does not matter*)
    fun says_no_more table (key, i) =
      (case outer_conditions table false key i of
        SOME conds =>
          admitted_at table key |> exists (fn j =>
            j <> i andalso
            (case outer_conditions table true key j of
              SOME conds' => subset (#same reading) (conds', conds)
            | NONE => false))
      | NONE => false);

    (*The admitted solutions of table, with those admitted without an evaluation that still say no
      more than another admitted solution of their entry left out: the latest first, each in the
      table without the later ones left out.  A solution admitted later stands deeper, so that
      leaving it out first lets the conditions of an earlier one be followed down*)
    fun leave_out table =
      fold (fn (key, i) => fn table' =>
          if says_no_more table' (key, i)
          then Keytab.update (key, remove (op =) i (admitted_at table' key)) table'
          else table')
        (! unevaluated) table;

    (*These solutions become the result, unless it would then show too many solutions: then
      nothing more enters.  The result is evaluated without the solutions that leave_out leaves
      out; its conditions are simplified for that; where that stops the search, the
      solutions have not entered.  Nothing more enters either once the result leaves no
      condition: no further solution can ask less.  entered: adds what the new one uses*)
    fun admit trial entered =
      let
        val given = leave_out trial;
        val (conj, n) = evaluate strict given;
      in
        if n > max_solution_number then stopped := true
        else
         (admitted := trial; evaluated := SOME (given, conj, n); entered ();
          if null conj orelse n = max_solution_number then stopped := true else ())
      end;

    (*A recorded solution enters the result.  Where it says no more than an admitted solution of
      its entry, the result says the same with it, and is not evaluated again.  It enters all
      the same: what its goals leave may yet grow, and the solutions recorded at them are
      judged*)
    fun judge (key, i) =
      let val trial = Keytab.update (key, admitted_at (! admitted) key @ [i]) (! admitted) in
        if says_no_more (! admitted) (key, i) then
         (admitted := trial; Unsynchronized.change unevaluated (cons (key, i));
          enter_solution key i)
        else admit trial (fn () => enter_solution key i)
      end;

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
        map_entry key (fn {solved, alts, waiting, twin} =>
          {solved = solved, alts = alts @ [alt_of frame], waiting = waiting, twin = twin});
        Unsynchronized.change pending (fn recorded => recorded @ [(key, i)]);
        if is_some (! first) then judge_pending () else ()
      end;

    (*An entry that becomes settled: where its solution leaves no condition and its goal is not
      solved without conditions yet, the goal is so from now on*)
    fun publish key goal ncond =
      if ncond = 0 andalso not (Inttab.defined (! unconditional_keys) (#1 key)) then
       (Unsynchronized.change unconditional_keys (Inttab.update (#1 key, key));
        on_solved goal (fn () => derivation Keytab.empty (goal, key)))
      else ();

    (*The one function that changes the state of an entry, from the old state and the new.  From
      being solved to solved, the waiting cells are released, the oldest first, and the list is
      emptied; every change puts back the branches set aside under the entry; becoming settled
      publishes, with the goal of the Done item that recorded the solution; becoming provisional
      publishes nothing; going back to being solved keeps the waiting cells*)
    fun change key goal {solved, alts, twin} =
      let
        val {solved = solved0, waiting, ...} = the_entry key;
        val first_solution = is_none solved0 andalso is_some solved;
      in
        map_entry key (K {solved = solved, alts = alts,
          waiting = if first_solution then [] else waiting, twin = twin});
        (case (solved, twin) of
          (SOME (_, ncond, _), NONE) => publish key goal ncond
        | _ => ());
        if first_solution then List.app (release push) (rev waiting) else ();
        put_back key
      end;


    (* tryings *)

    (*a frame with the outcome of its trying in it: the rule, and the conditions by position*)
    fun tried_form ({premises, closed, dist, steps, leap, ...}: ('g, 'r, 'c) frame) (rule, conds) =
      let
        fun fill (Condition _ :: ps) (c :: cs) = Condition c :: fill ps cs
          | fill (p :: ps) cs = p :: fill ps cs
          | fill [] _ = [];
      in
        {rule = rule, premises = fill premises conds, closed = closed, dist = dist,
         steps = steps, leap = leap, tried = NONE}: ('g, 'r, 'c) frame
      end;
    fun in_tried_form f = (case trying_of f of Known r => tried_form f r | _ => f);

    (*the roots of the take-backs so far, and the tryings found open*)
    val roots = Unsynchronized.ref 0;
    val open_tryings = Unsynchronized.ref 0;
    (*every trying that runs runs here*)
    fun force t =
      (case Lazy.peek t of
        SOME r => Exn.release r
      | NONE =>
          let val r = Lazy.force t
          in if holds_all (#2 r) then () else ignore (Unsynchronized.inc open_tryings); r end);
    (*the outcome of the trying of a frame, run where it has not run; none where it has none*)
    fun outcome f =
      (case trying_of f of
        No_Trying => NONE
      | Untried t => SOME (force t)
      | Known r => SOME r);
    fun holds f = (case outcome f of NONE => true | SOME (_, conds) => holds_all conds);
    (*the trying of the frame is known to leave a condition open*)
    fun known_open f = (case trying_of f of Known (_, conds) => not (holds_all conds) | _ => false);
    (*S1: the step of the frame is void, the goal being one that must be solved without
      conditions.  The same at the match and in the stop function*)
    fun void goal f = unconditional goal andalso known_open f;


    (* the Done item *)

    fun done_goal ({items = Done {goal, ...} :: _, ...}: ('g, 'r, 'c) branch) = goal
      | done_goal _ = raise Fail "Concept_Search_Kernel: a twin that is not at its Done item";

    (*the step of the frame leaves a condition, as far as is known: not while its trying has not
      run, nor where the goal must be solved without conditions*)
    fun costs goal f =
      (case trying_of f of
        Untried _ => false
      | _ =>
          not (unconditional goal) andalso
          exists (fn Condition c => not (trivial (as_written c)) | Subgoal _ => false)
            (#premises (in_tried_form f)));

    (*The numbers of a frame at its Done item, from the table, at every Done: the cost of its
      step, then (0, 0, 1), then the numbers of each entry it closed.  The cost, where the step
      leaves a condition: the distance of the goal plus the leap of the step, and one step that
      leaves conditions.  An entry being solved adds nothing: only S2 meets one, and such an
      entry was provisional, its goal leaving no condition*)
    fun own_numbers goal (f as {closed, dist, leap, ...}: ('g, 'r, 'c) frame) =
      let
        val (e, n, r) =
          fold (fn (_, k) => fn (e, n, r) =>
              (case #solved (the_entry k) of
                SOME (e1, n1, r1) => (e + e1, n + n1, r + r1)
              | NONE => (e, n, r)))
            closed (0, 0, 1);
      in if costs goal f then (e + dist + leap, n + 1, r) else (e, n, r) end;

    (*The one stop function: the first of S1 to S4 that holds for frame f at a Done item of the
      entry key and of goal.  S1: f is void; S2: the entry is settled and contains f, or, at the
      Done itself only, f's own effective distance is above the first solution's; S3: the entry
      is provisional; S4: an entry that f closed is being solved, the first in the order of the
      premises.  S4 is asked only once the search has taken an entry back, which is exact: only
      take_back makes a solved entry unsolved*)
    fun stop_at at_done key goal f =
      if void goal f then Void_Step
      else if settled key andalso
        (contains key f orelse
          at_done andalso #1 (own_numbers goal f) > #1 (the (#solved (the_entry key))))
      then Ends
      else if provisional key then Prov_Entry
      else if ! roots > 0 then
        (case find_first (fn (_, k) => not (solved k)) (rev (#closed f)) of
          SOME (_, k) => Wait_In k
        | NONE => Not_Stopped)
      else Not_Stopped;

    (*What becomes of a branch with these items and frames before it takes up its next goal:
      along its Done items D0, D1, ..., the innermost first.  At each Di with i > 0, a branch
      goes on where one of D0 ... D(i-1) is needed.  Then the stop function: S1 or S2, dropped at
      D0, else set aside under D0 ... D(i-1); S3, set aside under D0 ... Di; S4 (entry K), waits
      in K and is set aside under D0 ... D(i-1); none: at a solved entry the branch goes on, at
      one being solved the walk goes on.  A branch that can only end in solutions that contain an
      admitted one finds no alternative.  A cell that has come back stays in the waiting list
      until the next first solution, and no longer counts*)
    fun course_of items frames =
      let
        val dones =
          map_filter (fn Done {key, goal, ...} => SOME (key, goal) | Todo _ => NONE) items;
        fun walk inner ((key, goal) :: dones') (f :: frames') =
              (case stop_at false key goal f of
                Void_Step => if null inner then Drop else Park (NONE, rev inner)
              | Ends => if null inner then Drop else Park (NONE, rev inner)
              | Prov_Entry => Park (NONE, rev (key :: inner))
              | Wait_In k => Park (SOME k, rev inner)
              | Not_Stopped =>
                  if solved key orelse needed key then Go_On
                  else walk (key :: inner) dones' frames')
          | walk _ _ _ = Go_On;
      in walk [] dones frames end;

    (*a provisional entry becomes settled: its solution in its tried form, its twin dropped*)
    fun make_settled key =
      (case the_entry key of
        {solved = SOME nums, alts = _ :: alts, twin = SOME (tw as {frames = f :: _, ...}), ...} =>
          change key (done_goal tw)
            {solved = SOME nums, alts = alt_of (in_tried_form f) :: alts, twin = NONE}
      | _ => raise Fail "Concept_Search_Kernel: no provisional entry");

    (*The take-back of a provisional entry whose own trying is open, called only where a check
      finds it so.  The walk goes outward from the root along resting, and each provisional entry
      that it reaches whose solution closed a goal with the entry before goes back to being solved.
      So no provisional entry rests on an entry being solved, which a check would otherwise meet:
      it needs no stack and meets no cycle.  It makes no taker wait: S4 stops takers.  After the
      whole walk, each twin is judged by the stop function, as at its Done,
      without a push: S1 drops one whose own trying is open (the root's among them); S4 makes
      every other wait in the first entry, in the order of the premises, that its frame closed and
      that is being solved.  Every take-back has at its root a step whose own trying is known open,
      and each step is the root of one take-back at most: each trying is a Lazy value of its step;
      S1, the drop at step 3 of the Done and the drop of a twin whose own trying is open keep such a
      step from recording again; a take-back keeps the entry, so that take_up waits in it and expand
      never makes its steps again; the depth check bounds the table.  Between two roots, every run
      of a branch goes on through its items, or ends the branch, or parks it: each entry gets one
      first solution at most; each cell comes back once at most; a dearer branch is pushed back at a
      Done once per frame; an empty queue is followed by more work only where a confirmation changed
      the state of an entry, at a root or by making an entry settled, once per entry.  This holds
      only while S1 sits in the one stop function, take-backs happen only here, and a take-back
      keeps the entry.  Nor do the branches multiply: one is made for each step, and one more
      where an entry is first provisional, its twin beside the branch that goes on; an entry that
      is solved again makes none (record_done), but where may_differ holds*)
    fun take_back root =
      let
        val _ = Unsynchronized.inc roots;
        val _ =
          if ! roots > ! open_tryings then
            raise Fail "Concept_Search_Kernel: more take-backs than tryings found open"
          else ();
        fun rests_on e e' =
          (case the_entry e' of
            {twin = SOME {frames = {closed, ...} :: _, ...}, ...} =>
              exists (fn (_, k) => k = e) closed
          | _ => false);
        fun walk e gone =
          let
            val tw = the (#twin (the_entry e));
            val above = Keytab.lookup_list (! resting) e;
            val _ = Unsynchronized.change resting (Keytab.update (e, []));
            val _ = change e (done_goal tw) {solved = NONE, alts = [], twin = NONE};
          in fold (fn e' => rests_on e e' ? walk e') above ((e, tw) :: gone) end;
      in
        rev (walk root []) |> List.app (fn (e, tw) =>
          (case stop_at true e (done_goal tw) (hd (#frames tw)) of
            Void_Step => ()
          | Wait_In k => park (SOME k) [] tw
          | _ => raise Fail "Concept_Search_Kernel: a twin that rests on no entry taken back"))
      end;

    (*The check of an entry: a settled one stands; one being solved does not; a provisional one:
      its own trying is run; where it is open, the entry is taken back and does not stand; else
      the entries its solution closed are checked, in the order of the premises, up to the first
      that does not stand; where all stand, the entry becomes settled*)
    fun check key =
      if not (solved key) then false
      else if not (provisional key) then true
      else
        let val f = hd (#frames (the (#twin (the_entry key)))) in
          if holds f then
            if is_none (unchecked f) then (make_settled key; true) else false
          else (take_back key; false)
        end
    (*the first entry, in the order of the premises, that the frame closed and that does not
      stand*)
    and unchecked ({closed, ...}: ('g, 'r, 'c) frame) = find_first (not o check o #2) (rev closed);

    (*The confirmation of frames, for marks only: for each frame, the outermost first, its own
      trying is run (void where it is open), then the entries it closed are checked, in the order
      of the premises (pending where one does not stand); it stops at the first frame that is void
      or pending*)
    fun confirm frames =
      let
        fun go [] = Valid
          | go (f :: fs) =
              if not (holds f) then Void
              else
                (case unchecked f of
                  SOME _ => Pending
                | NONE => go fs);
      in go (rev frames) end;

    (*The marks registered, in the order of registration: the branch on which a mark arose; the
      entry E and the frames of that branch inside E; whether the mark is still read (one from
      key no longer once its goal is told again); what was found of it*)
    val registered =
      Unsynchronized.ref
        ([]: (('g, 'r, 'c) branch * (int * int) * ('g, 'r, 'c) frame list * (unit -> bool) *
          bool option Unsynchronized.ref) list);
    fun register b e inside live =
      let val verdict = Unsynchronized.ref NONE in
        registered := ! registered @ [(b, e, inside, live, verdict)];
        fn () => ! verdict = SOME true
      end;

    (*At an empty queue of a search without a first solution: the registrations not yet decided,
      in the order of registration, until one gives the queue work.  The first way: the branch is
      confirmed.  The second way: void where E is solved; else the branches of E's waiting cells
      that have not come back are confirmed, and only where one is valid, the frames inside E;
      pending where none is valid.  A registration is valid where either way is valid, void
      where both are void, and stays undecided otherwise; one still undecided when the search
      ends does not count.  Whether one gave the queue work*)
    fun confirm_registered () =
      let
        fun second e inside =
          if solved e then Void
          else if
            exists (fn (w, back) => not (! back) andalso confirm (#frames w) = Valid)
              (#waiting (the_entry e))
          then confirm inside
          else Pending;
        fun decide (b, e, inside, _, verdict) =
          let val first_way = confirm (#frames b) in
            if first_way = Valid then verdict := SOME true
            else
              (case (first_way, second e inside) of
                (_, Valid) => verdict := SOME true
              | (Void, Void) => verdict := SOME false
              | _ => ())
          end;
        fun go [] = false
          | go ((r as (_, _, _, live, verdict)) :: rs) =
              if is_some (! verdict) orelse not (live ()) then go rs
              else (decide r; if Queue.is_empty (! queue) then go rs else true);
      in go (! registered) end;

    (*Where a mark arises on branch b: for steps, entering is the entry being entered (E, with no
      frame inside it); for key, the goal that b takes up (E: the entry of its first Done item,
      the frame inside E: its innermost).  The mark is registered there; where there is no
      branch to confirm, the mark stands*)
    fun register_for (b as {frames, items, ...}: ('g, 'r, 'c) branch) entering =
      (case entering of
        SOME e => register b e []
      | NONE =>
          (case get_first (fn Done {key, ...} => SOME key | Todo _ => NONE) items of
            SOME e => register b e [hd frames]
          | NONE => stands));

    (* a branch *)

    (*Whether a second branch with these items could go another way than the first.  A goal that
      may leave conditions has an entry for each distance, and the first branch may wait for one
      that stays unsolved, while the goal is solved at another distance: a goal to do, whose key
      is not known before it is told, or a goal under way that unconditional_keys has.  Where the
      next item is a Done, both branches come to that first, and the question is asked again when
      its entry is solved again*)
    fun may_differ (items as Todo _ :: _) =
          items |> exists
            (fn Todo {goal, ...} => not (unconditional goal)
              | Done {key, goal, ...} =>
                  not (unconditional goal) andalso Inttab.defined (! unconditional_keys) (#1 key))
      | may_differ _ = false;

    fun run (b as {eff, ncond, nrules, items, frames}: ('g, 'r, 'c) branch) =
      (case items of
        [] =>
          (*the first solution, which alone shows one solution, enters the result: its
            conditions are simplified now; where that stops the search, the others stay as
            they are written*)
         (first := SOME eff;
          admit (! admitted) (fn () => enter top_key);
          judge_pending ())
      | Done {key, goal, eff = eff0, ncond = ncond0, nrules = nrules0} :: items' =>
          at_done b key goal (eff0, ncond0, nrules0) items'
      | Todo {goal, dist, steps, again} :: items' =>
          let
            val ancestors = under_way items';
            fun told () =
              SOME (key_of (situation dist steps ancestors (register_for b NONE)) goal)
                handle
                  WAIT k =>
                   (wait k
                     {eff = eff, ncond = ncond, nrules = nrules, frames = frames,
                      items =
                        Todo {goal = goal, dist = dist, steps = steps, again = true} :: items'};
                    NONE)
                | ASIDE => NONE;
            fun unless_contained go_on =
              (case course_of items' frames of
                Drop => ()
              | Park (need, under) => park need under b
              | Go_On => go_on ());
            fun take_up id =
              let
                val key =
                  the_default (entry_key goal id dist) (Inttab.lookup (! unconditional_keys) id);
              in
                (case Keytab.lookup (! table) key of
                  SOME {solved = SOME (eff1, ncond1, nrules1), ...} =>
                    let
                      val b' =
                        {eff = eff + eff1, ncond = ncond + ncond1, nrules = nrules + nrules1,
                         items = items', frames = close (goal, key) frames};
                    in
                      if eff + eff1 >= max_leaps then cut (eff + eff1)
                      (*dearer now: other branches may come first*)
                      else if eff1 > 0 orelse ncond1 > 0 then push b'
                      else run b'
                    end
                | SOME _ => wait key b
                | NONE =>
                    (*a goal that may leave conditions is not entered again while the same goal is
                      being solved below on this branch at another distance; one that must be
                      solved without conditions has no entry at another distance*)
                    (case find_first (fn (_, k) => #1 k = id) ancestors of
                      SOME (_, k) => wait k b
                    | NONE => expand b key goal dist steps items'))
              end;
          in
            (*no goal is told for a branch that is dropped or parked, but the goal that the
              problem counts on being told again; on that path course_of runs after told*)
            if again then Option.app (fn id => unless_contained (fn () => take_up id)) (told ())
            else unless_contained (fn () => Option.app take_up (told ()))
          end)

    (*The Done item of a branch with frame f, of goal and the entry key.  1. The stop function:
      S1 drops the branch, S2 ends it, S3 sets it aside under the entry, S4 makes it wait in K,
      its Done item first.  2. Where this Done reads the outcome, that is the top goal's or a
      goal's that may leave conditions, and f's trying has not run, it runs.  3. Where f's trying
      is known, its outcome goes into the frame; one that stays open drops the branch where the
      goal must be solved without conditions.  4. The numbers, from the table at every Done,
      never carried: the branch's are the Done item's plus the frame's own; at max_leaps the
      branch is dropped; at a settled entry it goes on only where it ties with the first solution
      and contains none admitted; at an entry being solved, a branch whose effective distance or
      steps that leave conditions are now above those it came with is pushed back, once per
      frame.  5. Where this Done reads the outcome, the provisional entries that f closed are
      checked, in the order of the premises, up to the first that does not stand, and the branch
      waits in that one.  6. The solution is recorded, by the state of the entry.  The top goal
      is never provisional: its solution is checked before it is recorded*)
    and at_done (b as {eff, ncond, items, frames, ...}: ('g, 'r, 'c) branch) key goal
        (eff0, ncond0, nrules0) items' =
      let val f = hd frames in
        (case stop_at true key goal f of
          Void_Step => ()
        | Ends => ()
        | Prov_Entry => park NONE [key] b
        | Wait_In k => park (SOME k) [] b
        | Not_Stopped =>
            let
              val reads = key = top_key orelse not (unconditional goal);
              val tried = (case trying_of f of No_Trying => false | _ => true);
              val _ = if reads then ignore (outcome f) else ();
              val f' = in_tried_form f;
            in
              if void goal f then ()
              else
                let
                  val own as (own_eff, own_ncond, own_nrules) = own_numbers goal f';
                  val (e, n) = (eff0 + own_eff, ncond0 + own_ncond);
                  val b' =
                    {eff = e, ncond = n, nrules = nrules0 + own_nrules, items = items,
                     frames = f' :: tl frames};
                  fun go_on () =
                    if reads then check_done b' key goal own items'
                    else record_done b' key goal own items';
                in
                  (*a step whose trying has left a condition open is judged by max_leaps here*)
                  if tried andalso costs goal f' then judged Leaps else ();
                  if e >= max_leaps then cut e
                  else
                    (case #solved (the_entry key) of
                      SOME (first_eff, _, _) =>
                        (*only a branch that has waited by WAIT can come with a cheaper one,
                          which is dropped like a dearer one*)
                        if own_eff = first_eff andalso not (contains key f') then go_on () else ()
                    | NONE => if e > eff orelse n > ncond then push b' else go_on ())
                end
            end)
      end

    (*step 5 of the Done: a check that fails on an entry that is still solved cannot happen*)
    and check_done (b as {frames, ...}: ('g, 'r, 'c) branch) key goal own items' =
      (case unchecked (hd frames) of
        NONE => record_done b key goal own items'
      | SOME (_, k) =>
          if solved k then raise Fail "Concept_Search_Kernel: a check failed on a solved entry"
          else park (SOME k) [] b)

    (*step 6 of the Done: at an entry being solved, its first solution, settled unless the trying
      of the frame has not run or an entry that the frame closed is provisional, else provisional
      with this branch as its twin; at a settled entry, a tie.  After a first solution the branch
      goes on with the entry closed.  Where the entry was taken back before, it ends here, and the
      branches that had closed a goal with the entry go on first in its place: the one that went
      on from the solution taken back is there still, or ended where this one would end.  It has
      nothing of that solution but the steps that it counts in the queue: a frame has the key of
      the entry that closed a goal, and the numbers are read at the Done; and where it is parked,
      it comes back once this one could go on.  Only where may_differ holds does this one go on
      too.  Where the entry is solved for now, the branches with a goal that has waited by WAIT go
      before all these, also those of other entries: they tell it before the entry may be taken
      back*)
    and record_done (b as {eff, ncond, nrules, frames, ...}: ('g, 'r, 'c) branch) key goal own
        items' =
      let val f = hd frames in
        (case the_entry key of
          {solved = SOME _, ...} => record key f
        | {waiting, ...} =>
            let
              val settles = is_none (#tried f) andalso forall (settled o #2) (#closed f);
              val ends = Keytab.defined (! resting) key andalso not (may_differ items');
              fun told_again ({items = Todo {again, ...} :: _, ...}: ('g, 'r, 'c) branch, _) = again
                | told_again _ = false;
              fun past ({frames, ...}: ('g, 'r, 'c) branch, _) =
                exists (exists (fn (_, k) => k = key) o #closed) frames;
              val cells = rev waiting;
            in
              if settles then ()
              else
               (Unsynchronized.change resting
                  (Keytab.default (key, []) #>
                    fold (fn (_, k) => provisional k ? Keytab.cons_list (k, key)) (#closed f));
                List.app (release (push_first ~2)) (filter told_again cells));
              if ends then List.app (release (push_first ~1)) (filter past cells) else ();
              change key goal
                {solved = SOME own, alts = [alt_of f], twin = if settles then NONE else SOME b};
              if ends then ()
              else
                run {eff = eff, ncond = ncond, nrules = nrules, items = items',
                  frames = close (goal, key) (tl frames)}
            end)
      end

    and expand (b as {eff, ncond, nrules, frames, ...}: ('g, 'r, 'c) branch) key goal dist
        steps items' =
      let
        val _ =
          Unsynchronized.change table
            (Keytab.update (key, {solved = NONE, alts = [], waiting = [], twin = NONE}));
        val _ =
          if trace then (Unsynchronized.change entered (cons (key, goal)); propose key b) else ();
        val done = Done {key = key, goal = goal, eff = eff, ncond = ncond, nrules = nrules};
        (*the top goal is under way on every branch while it is unsolved*)
        val top_under_way = if key = top_key orelse solved top_key then [] else [(top, top_key)];
        fun apply ({rule, premises, leap, tried, after_unconditional}: ('g, 'r, 'c) step) =
          let
            val goals = map_filter (fn Subgoal goal => SOME goal | Condition _ => NONE) premises;
            val open_written =
              exists (fn Condition c => not (trivial (as_written c)) | Subgoal _ => false) premises;
            (*a step whose conditions hold as written has no trying; one with a trying leaves
              conditions where the trying leaves one open, which is known at its Done*)
            val frame =
              {rule = rule, premises = premises, closed = [], dist = dist, steps = steps,
               leap = leap, tried = if open_written then tried else NONE};
            val conditional = open_written andalso is_none (#tried frame);
            val eff' = if conditional then eff + dist + leap else eff;
            (*a step with goals has its depth judged, and noted, before the bound is tested*)
            fun too_deep () =
              not (null goals) andalso
                (judged (Depth (steps + dist)); steps + dist >= max_search_distance);
          in
            (*S1 at the match: a trying known open already, where the goal must be solved
              without conditions.  The problem has made such a trying from what the search
              knows at the match, once, and keeps it: an open result that holds only where it
              was found may be written over later*)
            if unconditional goal andalso conditional orelse void goal frame orelse too_deep ()
            then ()
            else
             (if conditional then judged Leaps else ();
              if eff' >= max_leaps then cut eff'
              else
                push
                 {eff = eff',
                  ncond =
                    (if conditional then ncond + 1 else ncond) +
                    (if after_unconditional then 1 else 0),
                  nrules = nrules + 1,
                  items =
                    map (fn (g, keeps) =>
                      Todo
                       {goal = g, dist = if keeps then dist else dist + leap,
                        steps = steps + 1, again = false})
                      goals @ done :: items',
                  frames = frame :: frames})
          end;
      in
        List.app apply
          (steps_of
            (situation dist steps ((goal, key) :: top_under_way) (register_for b (SOME key)))
            goal)
      end;


    (* the queue is worked off *)

    fun work () =
      if ! stopped then ()
      else
        (case Queue.min (! queue) of
          NONE =>
            (*the marks registered are confirmed, the last thing before the search ends without
              a solution; where that gives the queue work, the search goes on*)
            if is_none (! first) andalso confirm_registered () then work () else ()
        | SOME (key, b) =>
            (*no branch left that can tie with the first solution*)
            if (case ! first of SOME distance => hd key > distance | NONE => false) then ()
            else (Unsynchronized.change queue (Queue.delete key); run b; work ()));


    (* the goals that stay unproved *)

    (*The entries reached from that of the top goal along proposals, each once, in preorder
      (section 3 of the trace design).  A branch that made an entry proposes it; one that waits
      in an entry proposes that one.  At an entry, the proposals that it makes, in the order in
      which they were made.  A proposal of an entry whose goal is solved at some distance is
      neither listed nor followed*)
    fun unproved () =
      let
        val solved_ids =
          Keytab.fold (fn ((id, _), {solved, ...}) => is_some solved ? Inttab.update (id, ()))
            (! table) Inttab.empty;
        val goals = Keytab.make (! entered);
        val proposals =
          Keytab.make_list
            (filter_out (fn (_, (_, (id, _))) => Inttab.defined solved_ids id) (rev (! proposed)));
        fun walk key (visited, reached) =
          if Keytab.defined visited key then (visited, reached)
          else
            let val listed = Keytab.lookup_list proposals key in
              fold (walk o #2) listed
                (Keytab.update (key, ()) visited,
                 {goal = the (Keytab.lookup goals key), needs = map #1 listed} :: reached)
            end;
      in rev (#2 (walk top_key (Keytab.empty, []))) end;

    val cut_short =
      (push
        {eff = 0, ncond = 0, nrules = 0,
         items = [Todo {goal = top, dist = top_dist, steps = top_steps, again = false}],
         frames = []};
       work (); false)
      handle STOP => true;
  in
    (case ! first of
      NONE =>
        Failed
          (if cut_short then Stopped
           else No_Plan {cut = ! least_cut, unproved = if trace then unproved () else []})
    | SOME distance =>
        let
          (*the result as it was last evaluated; none where reading the conditions of the
            first solution stopped the search: these stay as they are written*)
          val (final, conditions, count) =
            (case ! evaluated of
              SOME result => result
            | NONE =>
                let val (conditions, count) = evaluate lenient Keytab.empty
                in (Keytab.empty, conditions, count) end);
        in
          Found
           {derivation = derivation final (top, top_key),
            conditions = conditions, distance = distance, count = count, cut_short = cut_short}
        end)
  end;

(*the top goal is told first: a search that this stops, or whose top goal cannot be told,
  finds nothing*)
fun search (problem as {key, ...}: ('g, 'w, 'r, 'c, 's) problem) limits
    (start as {goal, dist, steps}) =
  (case
    SOME
      (SOME (key {dist = dist, steps = steps, under_way = [], register = K (K true)} goal)
        handle ASIDE => NONE)
      handle STOP => NONE
   of
    SOME (SOME id) => search_told problem limits start id
  | SOME NONE => Failed (No_Plan {cut = NONE, unproved = []})
  | NONE => Failed Stopped);

end;



(*** the goals that a call tells ***)

(*Goals told, counted as Simp_Steps counts simplifier steps: each on the counter of its call and
  on those of the closings around it; the one that a counter refuses raises the STOP of the
  kernel*)
structure Goal_Count = Concept_Type.Goal_Count;



(*** the search on the intro table ***)

signature CONCEPT_SEARCH =
sig
  val goal_limit: int Config.T
  val condition_solver_goal_limit: int Config.T
  val instantiate_rule_variables: bool Config.T
  val max_search_distance: int Config.T
  val max_leaps: int Config.T
  val max_solution_number: int Config.T
  val max_nesting_depth: int Config.T
  val solver_in_simp: bool Config.T
  val goal_from_simp: bool Config.T
  val has_applicable_rule: Proof.context -> term list -> term -> bool
  type closing = {solver: Simplifier.solver, bound: int option}
  val lookup_solver: Simplifier.solver
  val no_closing: closing
  val lookup_only: closing
  val simplifier: int option -> closing
  val fact_in_hand: Proof.context -> term ->
    ((Concept_Reasoner.entry * Concept_Package.step list) * thm lazy) option
  val inside_search: Proof.context -> bool
  val hypotheses_in_force: Proof.context -> int
  val with_premises: thm list -> Proof.context -> Proof.context
  (*for zone E: Concept_Type's, under the names it reads here*)
  exception Search_Needed
  val with_search_counter: int Unsynchronized.ref -> Proof.context -> Proof.context
  val cache_for_tests: bool Config.T
  val count_made_for_tests: int Unsynchronized.ref -> Proof.context -> Proof.context
  val count_goals_for_tests: int Unsynchronized.ref -> Proof.context -> Proof.context
  val count_walked_for_tests: int Unsynchronized.ref -> Proof.context -> Proof.context
  val count_closings_for_tests: {held: int Unsynchronized.ref, opened: int Unsynchronized.ref} ->
    Proof.context -> Proof.context
  val count_premise_states_for_tests:
    {made: int Unsynchronized.ref, found: int Unsynchronized.ref, noted: int Unsynchronized.ref,
      met: int Unsynchronized.ref} -> Proof.context -> Proof.context
  val distinct_states: ('a -> thm) -> 'a Seq.seq -> 'a Seq.seq
  type found = {derivation: Concept_Reasoner.derivation, closed: thm list}
  val search: {max_distance: int option, closing: closing} -> Proof.context -> term ->
    found Concept_Reasoner.result
  val search_with_counts: {max_distance: int option, closing: closing} -> Proof.context ->
    term ->
    found Concept_Reasoner.result * {keys: int, goals: int, way: Concept_Reasoner.entry list}
  val search_with_way: {max_distance: int option, closing: closing} -> Proof.context -> term ->
    found Concept_Reasoner.result * Concept_Reasoner.entry list * ((term -> term) -> unit)
  val may_loop: Proof.context -> Concept_Reasoner.entry list -> string
  val unconditional_with_way: closing -> Proof.context -> term ->
    found Concept_Reasoner.result * Concept_Reasoner.entry list
  val search_unconditional: closing -> Proof.context -> term -> found option
  val closing_run_for_tests: closing -> Proof.context -> term -> term * thm option option
  val tidy: Proof.context -> found -> {conditions: term list, proof: thm lazy}
  val prove: Proof.context -> found -> thm
  (*a rule as it is registered, for what reports rules: the theorem of its entry, and the name
    that was recorded at its registration, empty where it had none*)
  type rule = {thm: thm, name: Thm_Name.T}
  (*the second argument: the rules on the way to an entry that is a fact at hand, the latest
    first (Concept_Reasoner.take_premises_apart)*)
  val rules_taken: Proof.context -> (Concept_Reasoner.entry -> rule list) -> found -> rule list
  (*of a goal, and of a fact, without premises and parameters: the rules of the theory.  The term
    is a pattern: its schematic term and type variables stand for anything*)
  val backward_rules: Proof.context -> term -> rule list
  val forward_rules: Proof.context -> term -> rule list
end;

structure Concept_Search: CONCEPT_SEARCH =
struct

structure Intro = Concept_Reasoner;
structure Kernel = Concept_Search_Kernel;


(** options **)

(*the goals that one call may tell, and those that the searches inside one closing of a condition
  may tell: both read by the outermost search of a call, for the whole call*)
val goal_limit =
  Attrib.setup_config_int \<^binding>\<open>concept_fact_goal_limit\<close> (K 10000);
val condition_solver_goal_limit =
  Attrib.setup_config_int \<^binding>\<open>concept_fact_condition_solver_goal_limit\<close>
    (K 1000);
(*whether the variables that a rule leaves get values from the solver of the conditions: read by
  the outermost search of a call, for the whole call*)
val instantiate_rule_variables =
  Attrib.setup_config_bool \<^binding>\<open>concept_fact_instantiate_rule_variables\<close>
    (K true);
val max_search_distance =
  Attrib.setup_config_int \<^binding>\<open>concept_fact_max_search_distance\<close> (K 100);
val max_leaps = Attrib.setup_config_int \<^binding>\<open>concept_fact_max_leaps\<close> (K 20);
val max_solution_number =
  Attrib.setup_config_int \<^binding>\<open>concept_fact_max_solution_number\<close> (K 10);

(*in the words of its documentation (the owner, 2026-12-25 about 08:43 UTC):*)

(*concept_fact_max_nesting_depth (default 32)
  How deeply searches of concept_fact may nest.  concept_fact closes the conditions of the
  rules that it uses with the simplifier, and the simplifier calls concept_fact for a subgoal
  that is a concept fact: that search runs inside the first one.  A search that would have
  more than this many searches around it is not made, and its goal stays unproved there.*)

val max_nesting_depth =
  Attrib.setup_config_int \<^binding>\<open>concept_fact_max_nesting_depth\<close> (K 32);

(*The option of the solver concept_fact (concept_fact.ML), declared here for option_values.  In
  the words of its documentation (the owner, 2026-12-03 09:43:13 UTC):*)

(*concept_fact_solver_in_simp (default true)
  Whether the simplifier calls concept_fact to prove a subgoal that is a concept fact.  Set it
  to false, for a theory by "declare" or for one proof step by "using", to switch that off.*)

(*an option, since a user has no way to take a solver out of a simpset*)
val solver_in_simp =
  Attrib.setup_config_bool \<^binding>\<open>concept_fact_solver_in_simp\<close> (K true);

(*whether the goal of the search comes from simp: the solver concept_fact puts it on the context
  of its search alone, not on what it does around that search.  Its value arguments are as the
  simpset of that moment writes them.  A search reads it once and does not pass it on
  (searched)*)
val goal_from_simp = Config.declare_bool ("concept_goal_from_simp", \<^here>) (K false);

(*The values of the options of session Concept that a search or its work reads (its closings,
  the runs of the selector Simpset, the mksimps handler), taken by the outermost search of a
  call: a record made under other values is not given (item 1 of the key, 37.1 of
  CONCEPT_DESIGN_B_REASONING.md).  Not here: the traces, which turn the cache off;
  concept_fact_max_leaps, which comes in as max_leaps; concept_making_form, item 7 of the key;
  concept_pattern_values, which select reads: only value_conv sets it, for define_instance,
  where no table of searches spans the change*)
type option_values =
 {goal_limit: int, condition_solver_goal_limit: int, max_search_distance: int,
  max_solution_number: int, max_nesting_depth: int, condition_solver_step_limit: int,
  selector_simp_step_limit: int, extraction_limit_in_nested: int,
  instantiate_rule_variables: bool, solver_in_simp: bool};

fun option_values ctxt : option_values =
 {goal_limit = Config.get ctxt goal_limit,
  condition_solver_goal_limit = Config.get ctxt condition_solver_goal_limit,
  max_search_distance = Config.get ctxt max_search_distance,
  max_solution_number = Config.get ctxt max_solution_number,
  max_nesting_depth = Config.get ctxt max_nesting_depth,
  condition_solver_step_limit = Config.get ctxt Concept_Type.condition_solver_step_limit,
  selector_simp_step_limit = Config.get ctxt Concept_Type.selector_simp_step_limit,
  extraction_limit_in_nested = Config.get ctxt Intro.extraction_limit_in_nested,
  instantiate_rule_variables = Config.get ctxt instantiate_rule_variables,
  solver_in_simp = Config.get ctxt solver_in_simp};



(** goals and conditions **)

(*what stands around the fact of a concept premise !!xs. H1 ==> ... ==> Hn ==> C t (4.1 of the
  search plan): the parameters, each the name of its binder with the free variable that the
  fact and the hypotheses have for it, and the hypotheses.  Nothing stands around a fact where
  there are neither.  The hypotheses in force at a goal are a wrapper too: the premises in force
  where the search starts (local_prem_thms), then those that the wrappers on the path from the
  top goal down to the goal add (stands_under: a copy of hypotheses in force adds none), the
  outermost first*)
type wrapper = {params: (string * (string * typ)) list, hyps: term list};

val no_wrapper: wrapper = {params = [], hyps = []};

(*A from !!xs. A at the parameters of a wrapper*)
fun at_params cert ({params, ...}: wrapper) = fold (Thm.forall_elim o cert o Free o #2) params;

(*The hypotheses in force at a goal of the proposition prop: those at the goal it comes from,
  then those of its own wrapper, unless the wrapper is a copy of hypotheses in force: at one
  instance of its parameters that prop does not have, each of its hypotheses is one in force.
  A copy adds no hypothesis; its parameters are added all the same, they only bind*)
fun stands_under thy (outer: wrapper) ({params, hyps}: wrapper) prop : wrapper =
  let
    val own = filter_out (fn (_, v) => Logic.occs (Free v, prop)) params;
    val idx = fold (Integer.max o Term.maxidx_of_term) (prop :: #hyps outer @ hyps) ~1 + 1;
    val schematic =
      Term.subst_free (map (fn (_, (x, T)) => (Free (x, T), Var ((x, idx), T))) own);
    (*only the parameters are instantiated: a variable of a rule matches itself, up to eta, as
      Pattern.match binds one that is applied to bound variables*)
    fun only_own (tyenv, tenv) =
      Vartab.forall (fn (v, (S, T)) => T = TVar (v, S)) tyenv andalso
      Vartab.forall (fn ((x, i), (T, t)) =>
        i = idx orelse Envir.aeconv (t, Var ((x, i), T))) tenv;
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

(*How a goal that has been told is solved by steps.  form: its form; id: a number that two goals
  of the search share exactly where they have the same form under the same hypotheses in force;
  from_form: where the goal is written otherwise than its form, the equation W == F between the
  two, and only: the goal is tried through the goal of its form alone, because another goal of
  its form was under way on its branch when it was told (4.5 of the search plan)*)
type source = {form: Intro.form, id: int, from_form: {equation: thm lazy, only: bool} option};

(*What a search knows of a goal.  Untold: the marks are the goals under way around the search
  that have kept it so.  Told: how it is solved, and the hypotheses in force at it*)
datatype told =
    Untold of mark list
  | Told of {source: source, around: wrapper};

(*A goal is keyed and matched by its own proposition (4 of the search plan).
  prop: C t, as a rule writes it or as the caller does, in beta-eta normal form, or the form of
  such a goal; of_form: for the goal of a form, that form, which is its own; wrapper: its own;
  outer: the hypotheses in force at the goal it comes from; unconditional: only a solution that
  leaves no condition is one of it, and so with every goal that comes from it; way: the rules
  applied on the way from the top goal of the call down to it, each to a premise of the one
  before or to a goal of a search started by the step of the one before, the last applied first;
  through_values: it is tried by the entries that match it at its structure positions alone
  (CONCEPT_SKELETON_MATCHING_PLAN.md 2.3).
  A search started where a condition is read for the user goes on from the top goal of the
  search that reads it*)
type goal =
 {prop: term, of_form: Intro.form option, told: told Unsynchronized.ref, wrapper: wrapper,
  outer: wrapper, unconditional: bool, way: Intro.entry list, through_values: bool};

fun goal_of way unconditional outer wrapper prop : goal =
  {prop = prop, of_form = NONE, told = Unsynchronized.ref (Untold []), wrapper = wrapper,
   outer = outer, unconditional = unconditional, way = way, through_values = false};

(*of a goal that has been told*)
fun told_of ({told, ...}: goal) =
  (case ! told of
    Told told' => told'
  | Untold _ => raise Fail "Concept_Search.told_of: a goal that is not told");

(*the form of a goal that has been told, as a proposition*)
fun form_prop_of goal = Intro.form_prop (#form (#source (told_of goal)));

(*the goal of the form of a goal that has been told, where the two differ: it stands under the
  hypotheses in force at that goal, with no wrapper of its own, and must be solved without
  conditions where that goal must; no rule leads from that goal to it*)
fun form_goal ({unconditional, way, ...}: goal) form around : goal =
  {prop = Intro.form_prop form, of_form = SOME form, told = Unsynchronized.ref (Untold []),
   wrapper = no_wrapper, outer = around, unconditional = unconditional, way = way,
   through_values = false};

(*the goal through value arguments of a goal that has been told and is its own form: the same
  proposition, standing as the goal of its form does*)
fun goal_through_values (goal: goal) form around : goal =
  {prop = #prop goal, of_form = SOME form, told = Unsynchronized.ref (Untold []),
   wrapper = no_wrapper, outer = around, unconditional = #unconditional goal, way = #way goal,
   through_values = true};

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

(*A condition as a rule leaves it, with what selector_equation and the closing make of it.
  simp: cond == what is given to the user, in beta-eta normal form like cond, where the two
  differ; closed: H1 ==> ... ==> Hn ==> what is given to the user, the Hi the hypotheses of
  around, where a closing has closed it; how: the subgoals that one run of the solver took, that
  of the condition among them, with what became of them: one subgoal, but for the conditions of
  a set of variables that a rule leaves, which a run for values takes together; around: the
  hypotheses in force where the condition stands*)
type cond =
 {cond: term, simp: Intro.equation option, closed: thm option, how: (term list * how) option,
  around: wrapper};

fun intro_cond ({cond, simp, closed, ...}: cond) = {cond = cond, simp = simp, closed = closed};
fun of_intro {cond, simp, closed} : cond =
  {cond = cond, simp = simp, closed = closed, how = NONE, around = no_wrapper};
fun written around cond : cond =
  {cond = cond, simp = NONE, closed = NONE, how = NONE, around = around};

fun is_true prop = prop aconv \<^prop>\<open>True\<close>;
val shown = Intro.shown_condition o intro_cond;
fun holds (c: cond) = is_some (#closed c) orelse is_true (shown c);

(*cond == what the selector Simpset makes of it, pruned by Concept_Type.meta_true_conv, in
  beta-eta normal form, where the two differ: what is given to the user.  So a condition that
  becomes True holds, and True ==> P is P.  Nothing is made where neither may change cond.  The
  premises of a condition are rewritten too: a goal written otherwise than its form and the goal
  of its form leave the same condition then, also where the structure term stands in a premise
  of the condition (4.11 of the search plan).  The selector Simpset runs with the schematic
  variables of cond fixed; the pruning alone, a conversion, needs no fixing*)
fun selector_equation ctxt cond =
  let
    fun pruning ctxt' = Concept_Type.meta_true_conv ctxt' then_conv Drule.beta_eta_conversion;
    fun changed eq = if Thm.is_reflexive eq then NONE else SOME eq;
  in
    if Concept_Type.may_rewrite ctxt cond then
      changed (Concept_Type.fixing ctxt [cond] (fn ctxt' => fn _ => fn fix =>
        (Concept_Type.selector_full_conv ctxt' then_conv pruning ctxt')
          (Thm.cterm_of ctxt' (fix cond))))
    else if Concept_Type.has_meta_true_redex cond then
      changed (pruning ctxt (Thm.cterm_of ctxt cond))
    else NONE
  end;

(*a literal of the conditions as a formula, and as the proposition for the user: a condition as
  it is shown, a disjunction as one formula, a literal under a wrapper as its proposition under
  the wrapper; an alternative that leaves nothing is True*)
fun literal_formula (Kernel.Cond c) = Intro.formula_of (shown c)
  | literal_formula (Kernel.Or branches) = foldr1 HOLogic.mk_disj (map conjunction branches)
  | literal_formula (Kernel.Under (w, lit)) = Intro.formula_of (under_formula w lit)
and conjunction [] = \<^Const>\<open>True\<close>
  | conjunction lits = foldr1 HOLogic.mk_conj (map literal_formula lits)
and under_formula w lit = Intro.under w (HOLogic.mk_Trueprop (literal_formula lit));

fun literal_prop (Kernel.Cond c) = shown c
  | literal_prop (Kernel.Under (w, lit)) = Intro.under w (literal_prop lit)
  | literal_prop lit = HOLogic.mk_Trueprop (literal_formula lit);

(*two wrappers with the same free variables for their parameters: of one opening of a premise;
  with the same hypotheses too, they are that opening, and what stands under it reads as it is*)
fun same_variables ({params, ...}: wrapper, {params = params', ...}: wrapper) =
  map #2 params = map #2 params';
fun same_opening (w as {hyps, ...}: wrapper, w' as {hyps = hyps', ...}: wrapper) =
  same_variables (w, w') andalso eq_list (op aconv) (hyps, hyps');

(*A literal lit under a wrapper w' as it reads under a wrapper w: lit with the parameters of w'
  renamed to those of w, one by one, where the two propositions under their wrappers are then
  one up to the names of bound variables; else none.  So what is accepted says under w what
  lit says under w', whatever stands in lit: a literal that speaks of a parameter of w is
  refused by the comparison itself, and so is one in which the renaming would put a parameter
  of w under a wrapper of lit that binds it.  Two rules, and the two
  ways to one goal (4.11 of the search plan), give the parameters of what says the same
  different free variables, and may name their binders differently.  A condition of a literal
  is open, and is kept as it is shown.
  The walk that makes the theorem finds what the cleaning dropped because a reading accepted
  one way round is accepted the other way round: the variable of a parameter is new for each
  opening of a premise (open_premise), and no entry of the table stands inside itself*)
fun at_wrapper (w as {params, ...}: wrapper, (w' as {params = params', ...}: wrapper, lit)) =
  if map (#2 o #2) params <> map (#2 o #2) params' then NONE
  else if same_variables (w, w') then if same_opening (w, w') then SOME lit else NONE
  else
    let
      val rename =
        Term.subst_free (map2 (fn (_, v') => fn (_, v) => (Free v', Free v)) params' params);
      fun renamed (Kernel.Cond c) = Kernel.Cond (written no_wrapper (rename (shown c)))
        | renamed (Kernel.Or branches) = Kernel.Or (map (map renamed) branches)
        | renamed (Kernel.Under ({params, hyps}: wrapper, lit)) =
            Kernel.Under ({params = params, hyps = map rename hyps}, renamed lit);
      val lit' = renamed lit;
    in
      if literal_prop (Kernel.Under (w, lit')) aconv literal_prop (Kernel.Under (w', lit))
      then SOME lit' else NONE
    end;

(*conditions are read as they are given to the user; wrapper: that of a goal, its hypotheses
  as they are shown*)
fun reading (wrapper: 'g -> wrapper) : ('g, wrapper, cond) Kernel.reading =
  {wrapper = (fn {params = [], hyps = []} => NONE | w => SOME w) o wrapper,
   trivial = holds, same = fn (c, c') => shown c aconv shown c', at_wrapper = at_wrapper};

(*the conditions of a derivation, those of each number once, in the order of the premises*)
fun conds (derivation: ('g, 'r, cond) Kernel.derivation) =
  build_rev (derivation |>
    Kernel.fold_premises (fn Kernel.Condition c => cons c | Kernel.Subgoal _ => I));

(*with concept_fact_trace: what has closed the conditions of a result, those that rules leave
  and then those run at the end of the search (at_end), and the runs on them that reached a
  bound of the closings of the call: steps, goals*)
fun trace_conditions ctxt {steps, goals} derivation at_end =
  let
    val show = Syntax.string_of_term ctxt;
    fun stopped cs n unit =
      "the simplification of " ^
      (case cs of [_] => "a condition" | _ => string_of_int (length cs) ^ " conditions") ^
      " stopped: it reached its bound of " ^ string_of_int n ^ " " ^ unit ^
      (if n = 1 then "" else "s") ^
      implode (map (fn c => "\n  simplifying: " ^ show c) cs);
    fun line (cs, Solved name) =
          cat_lines (cs |> map (fn c =>
            "a condition was closed by " ^ name ^ ":\n  condition: " ^ show c))
      | line (cs, Bound Steps) = stopped cs (the steps) "simplifier step"
      | line (cs, Bound Goals) = stopped cs goals "goal";
  in
    List.app (tracing o line) (distinct (op =) (map_filter #how (conds derivation) @ at_end))
  end;

(*with concept_fact_trace: that a search inside the outermost search of a call, the one for the
  goal prop, was not made, because of limit, the value of concept_fact_max_nesting_depth*)
fun trace_nesting ctxt prop limit =
  tracing ("concept_fact: in the search for the goal " ^ quote (Syntax.string_of_term ctxt prop) ^
    ", a search was not made: it would have had more than " ^ string_of_int limit ^
    (if limit = 1 then " search" else " searches") ^ " around it");

(*Name the parameters of wrappers as their binders, consistently across the terms of a line.*)
fun binder_names (params: (string * (string * typ)) list) ts =
  if null params then I
  else
    let
      val others = subtract (op =) (map (#1 o #2) params) (fold Term.add_free_names ts []);
      val xs = Name.variant_list others (map #1 params);
    in Term.subst_free (map2 (fn (_, v) => fn x => (Free v, Free (x, #2 v))) params xs) end;

fun with_binder_names params t = binder_names params [t] t;

(*where a search traces (trace): a line on the goal prop, such as how it stands to its form
  (section 6 of the search plan), under the parameters in force at it; text makes what follows
  the goal.  shown: a term as the line shows it*)
fun trace_goal_as shown trace ctxt params prop text =
  if trace then
    let val show = quote o Syntax.string_of_term ctxt o with_binder_names params o shown
    in tracing ("concept_fact: the goal " ^ show prop ^ text show) end
  else ();

val trace_goal = trace_goal_as I;



(** the solvers of conditions **)

(*What the context in which the solver of a call runs tells every solver of the call, put where
  that context is made: in_force, the number of the hypotheses in force that the subgoal has
  after its parameters, the condition following them*)
structure Solver_Context = Proof_Data
(
  type T = {in_force: int} option;
  fun init _ = NONE;
);

(*that number; 0 outside the context of a solver (6.1 and 6.2 of
  CONCEPT_DESIGN_B_REASONING.md)*)
fun hypotheses_in_force ctxt =
  (case Solver_Context.get ctxt of SOME {in_force} => in_force | NONE => 0);

(*The facts in hand are the forms of the facts of the context that the lookup table holds, each
  by its parts: the fact as written and as it was simplified when it came in, opened at its
  conjunctions and universal quantifications.  The solver that looks up facts and
  with_facts_in_hand are all that the search reads of them.  No rule of the simplifier is made
  of a fact (the owner's decision of 2026-12-03)*)

(*each state of a sequence once, the first one staying: a later state with the proposition of an
  earlier one, up to eta, leads where that one leads (Search.DEPTH_FIRST keeps each solution
  once); the hypotheses of the two may differ.  state: the state of a result*)
fun distinct_states state results =
  let
    fun pull seen results =
      Seq.make (fn () =>
        (case Seq.pull results of
          SOME (result, results') =>
            let val prop = Envir.eta_contract (Thm.full_prop_of (state result)) in
              if Termtab.defined seen prop then Seq.pull (pull seen results')
              else SOME (result, pull (Termtab.insert_set prop seen) results')
            end
        | NONE => NONE));
  in pull Termtab.empty results end;

(*the states in which tac has closed subgoal i (SOLVED'), each once (distinct_states).  Closing
  a subgoal without a schematic variable instantiates nothing, so every such state has the
  proposition of the first: there the first alone is taken, and no later one is made*)
fun distinct_closings tac =
  SUBGOAL (fn (goal, i) =>
    if Term.is_schematic goal then distinct_states I o SOLVED' tac i
    else Seq.take 1 o SOLVED' tac i);

(*tac on subgoal i, then the subgoals that it puts in place of i closed by close, the first one
  first, with backtracking over their closings (distinct_closings): as the simplifier closes the
  conditions of a rule (solve_all_tac) and as a run closes the conditions of a set, so that a
  value that one gets is there for those after it*)
fun then_each tac close =
  SELECT_GOAL (tac 1 THEN DEPTH_SOLVE (distinct_closings close 1));

(*The rules by which a conclusion is taken apart: the introduction rules that HOL and Set declare
  for the method rule (HOL.thy, [Pure.intro!] and [Pure.intro]; Set.thy, ballI), at the
  connectives at which a fact is taken apart (Intro.fact_parts: conjunction, implication,
  universal and bounded universal quantification) and at disjunction, whose proof is a choice;
  without TrueI and refl, which are facts of logic below, notI, whose False only a contradiction
  closes, and iffI.  Applied by matching, as the solver of HOL applies conjI: the step
  instantiates nothing in the subgoal, and a conclusion with a variable at its head is not taken
  apart.  The left disjunct first*)
val intro_rules = @{thms conjI impI allI ballI disjI1 disjI2};

(*The same at the existential and the bounded existential quantification (HOL.thy, [Pure.intro];
  Set.thy, bexI), whose proof is a choice that a later unification makes: the step leaves a
  variable for the witness, to which the solver below it gives values as to a variable of a run
  for values (for_values), so from facts alone.  bexI has the body closed before the membership,
  so that the body chooses the witness*)
val existential_rules = @{thms exI bexI};

(*the rules [sym] of HOL: an equation, and a negated one, the other way round*)
val sym_rules = @{thms sym not_sym};

(*the facts of logic by which a subgoal is closed: those of the solver of HOL (x == x, True,
  x = x) and of the method assumption (TERM x)*)
val logic_facts = [Drule.reflexive_thm, @{thm TrueI}, @{thm refl}, Drule.termI];

(*a proposition with premises or parameters of its own: Goal.assume_rule_tac takes such a
  premise for a rule*)
fun non_atomic (\<^Const_>\<open>Pure.imp for _ _\<close>) = true
  | non_atomic (\<^Const_>\<open>Pure.all _ for _\<close>) = true
  | non_atomic _ = false;

(*whether Intro.fact_parts may take a proposition apart, read without inference: it has
  parameters or premises of its own, as Goal.assume_rule_tac reads a premise, or the head of its
  conclusion is a connective at which the simplifier of HOL takes a premise apart
  (Simpdata.mksimps_pairs).  A premise that it does not admit is one that assume_tac uses as it
  stands*)
fun opens (\<^Const_>\<open>Trueprop for t\<close>) =
      (case Term.head_of t of
        Const (c, _) => AList.defined (op =) Simpdata.mksimps_pairs c
      | _ => false)
  | opens t = non_atomic t;

(*What the solver that looks up facts rewrites: a theorem brought to HHF normal form, by f.
  That rewriting counts on a counter of its own, not on those of the closing around, so that a
  closing does not reach its bound by the premises and facts in hand.  Its rules end: a step
  moves one !! above one ==> or takes one sort constraint away, so the steps are fewer than the
  square of the size of the proposition.  That is the bound, which is never reached*)
fun rewriting_alone f ctxt th =
  let val size = Term.size_of_term (Thm.prop_of th)
  in the (Simp_Steps.limited_alone (size * size) (fn ctxt' => f ctxt' th) ctxt) end;

(*the parts of a theorem (Intro.fact_parts, which makes its HHF normal form first)*)
val parts_alone = rewriting_alone Intro.fact_parts;

(*the premises of the subgoal goal that admitted admits, the parameters of the subgoal schematic
  in them, as Goal.assume_rule_tac makes them*)
fun schematic_premises ctxt admitted goal =
  let val ((_, goal'), ctxt') = Variable.focus_cterm NONE goal ctxt in
    Drule.strip_imp_prems (Drule.cterm_rule (singleton (Variable.export ctxt' ctxt)) goal')
    |> filter (admitted o Thm.term_of)
  end;

(*whether the conclusion t of a subgoal has a schematic variable at its head: it unifies with
  the conclusion of every rule*)
fun flexible (\<^Const_>\<open>Trueprop for t\<close>) = is_Var (Term.head_of t)
  | flexible t = is_Var (Term.head_of t);

(*The parts of the premises of the subgoal goal, premise by premise, of those that opens admits:
  a premise R taken as the rule R ==> R, the parameters of the subgoal schematic in it, as
  Goal.assume_rule_tac makes it, and that rule opened (Intro.fact_parts, which makes its HHF
  normal form first); R ==> R itself, which assume_tac is, left out.  Those whose only premise
  is R, then those with premises of their own.  Where no premise is admitted, nothing is
  focused*)
fun premise_parts ctxt goal =
  if not (exists opens (Logic.strip_assums_hyp (Thm.term_of goal))) then ([], [])
  else
    let
      fun parts R =
        parts_alone ctxt (Thm.trivial R)
        |> filter_out (fn th =>
          Thm.nprems_of th = 1 andalso
            Thm.concl_of th aconv Envir.beta_eta_contract (Thm.term_of R));
    in
      schematic_premises ctxt opens goal
      |> maps parts
      |> List.partition (fn th => Thm.nprems_of th = 1)
    end;

(*The rules ths applied to a subgoal in their order, each by eresolution (elim), which consumes
  the first premise of the rule against a premise of the subgoal, or by resolution.  Where the
  solver gives values (for_values) and the conclusion of a rule has a schematic variable that the
  consumed premise lacks, one of its own, the rule is applied by matching, as the simplifier
  applies a conditional rule: it takes the terms of the subgoal for its variables and gives a
  variable of the subgoal no term that it builds around one of its own.  So a value comes from a
  fact, at most narrowed by the premises of a rule; a closure law gives no products*)
fun rules_tac ctxt elim for_values ths =
  let
    fun own_variables th =
      let val consumed = if elim then Term.add_var_names (Thm.major_prem_of th) [] else [] in
        Term.add_var_names (Thm.concl_of th) []
        |> exists (fn xi => not (member (op =) consumed xi))
      end;
    fun rule_tac th =
      (if for_values andalso own_variables th then bimatch_tac else biresolve_tac)
        ctxt [(elim, th)];
  in fold_rev (curry op APPEND' o rule_tac) ths (K no_tac) end;

(*A subgoal closed by its premises as they stand, nothing in it instantiated: by a premise that
  is its conclusion; or by a premise with premises of its own that concludes it, taken as a
  rule as Goal.assume_rule_tac takes one, each of its premises closed so in turn.  So a
  subgoal P ==> P is closed whatever P is, however deep the premises of its premises go.
  A step takes one premise away and matches what is there: it ends*)
fun literal_tac ctxt =
  eq_assume_tac ORELSE'
  CSUBGOAL (fn (goal, i) =>
    let
      val rules =
        schematic_premises ctxt non_atomic goal
        |> map (rewriting_alone Raw_Simplifier.norm_hhf ctxt o Thm.trivial);
    in
      FIRST' (map (fn rule => ematch_tac ctxt [rule] THEN_ALL_NEW literal_tac ctxt) rules) i
    end);

(*The solver that looks up facts: the solver of HOL (Simpdata.unsafe_solver_tac) over every fact
  in hand, wherever it stands, by its parts (Intro.fact_parts), the results of one sequence.  A
  subgoal A =simp=> B is first made A ==> B, as the solver of HOL makes it.  Then, in this
  order:
  - a fact as it stands: a premise of the subgoal (assume_tac); a fact of logic; a premise
    False (FalseE); a part of a premise R of the subgoal whose only premise is R (eresolve_tac);
    a part without premises of a premise of the simplifier, then a part of the lookup table,
    which has none; the premises of the subgoal as they stand, at any depth of the premises
    of their premises (literal_tac): a condition that is literally a hypothesis in force is
    closed whatever its shape;
  - while depth allows, and where the conclusion has no variable at its head: a part with
    premises of its own taken as a rule (rules_tac), of a premise of the subgoal, then of a
    premise of the simplifier, its premises closed by this solver at one depth less, the first
    one first;
  - the same on an equation or a negated one read the other way round (sym_rules), once;
  - while the budget allows, the conclusion taken apart by intro_rules, then by
    existential_rules, each part closed by this solver with one step less of the budget, the
    first one first.
  A part of a premise R of the subgoal is of the rule R ==> ... that Goal.assume_rule_tac makes,
  applied as it applies one: R is then no premise for the premises of that rule, so on one path
  a premise is taken as a rule once.  Depth 2: two rules on a path, as a premise taken as a rule
  whose premises the method assumption closes, itself by a premise taken as a rule.  The budget
  is the size (Term.size_of_term) of the conclusion where it comes to this solver, at first and
  as a premise of a rule.  A step of taking apart takes away an occurrence of a connective of
  that conclusion, which has fewer of them than its size, so the budget never stops the taking
  apart of what the conclusion has; it stops that of the connectives that a value from a fact
  brings into a later part, which can bring the conclusion back (EX x. F x & x beside the fact
  F (EX x. F x & x)).  Nothing is focused, so nothing is fixed: a schematic variable of a term
  or a type of the subgoal gets its values from the facts by unification; where the subgoal has
  one, and below existential_rules, whose witness is one, the solver gives values (for_values),
  and no rule gives it a term of its own making (rules_tac).  In the closing of a condition
  every variable is fixed but such a witness.  It ends: a rule lowers the depth, sym_rules is
  followed by facts alone, and a step of taking apart lowers the budget.  It starts no search,
  and what literal_tac rewrites to HHF normal form counts on a counter of its own, not on those
  of the closing around.
  One fact may give one state twice; each closing takes each state once (distinct_closings).
  The ready-made solver (simplifier_solver) also has the simplifier try it first at the end of
  the simplification that it runs, on what that leaves of a condition where it has changed it,
  the other solvers after it; on the conditions of the rules that the simplifier tries it takes
  no part*)
val lookup_solver =
  Simplifier.mk_solver "concept_fact lookup" (fn ctxt =>
    let
      (*the premises of the simplifier, each by its parts where opens admits it, the latest
        batch first, each batch in the order given: those without premises, then those with;
        made once in a call, as the solver of HOL reads them, where they are first needed*)
      val simp_prems =
        Lazy.lazy (fn () =>
          Simplifier.prems_of ctxt
          |> maps (fn th => if opens (Thm.prop_of th) then parts_alone ctxt th else [th])
          |> List.partition Thm.no_prems);
      fun lookup_tac depth for_values =
        CSUBGOAL (fn (goal, i) =>
          taking_apart depth (Term.size_of_term (Logic.strip_assums_concl (Thm.term_of goal)))
            for_values i)
      and taking_apart depth budget for_values i st =
        (facts_tac depth for_values APPEND'
          then_each (match_tac ctxt sym_rules) (facts_tac depth for_values) APPEND'
          (if budget = 0 then K no_tac
           else
             then_each (match_tac ctxt intro_rules)
               (taking_apart depth (budget - 1) for_values) APPEND'
             then_each (match_tac ctxt existential_rules)
               (taking_apart depth (budget - 1) true))) i st
      and facts_tac depth for_values =
        CSUBGOAL (fn (goal, i) =>
          let
            val concl = Envir.beta_eta_contract (Logic.strip_assums_concl (Thm.term_of goal));
            (*made where they are first needed*)
            val premises = Lazy.lazy (fn () => premise_parts ctxt goal);
            fun premise_tac j st = eresolve_tac ctxt (#1 (Lazy.force premises)) j st;
            (*the premises of the simplifier first; then the parts of the lookup table whose
              conclusions may unify with concl, the latest first, none of which has premises*)
            fun outside_tac j st =
              resolve_tac ctxt (#1 (Lazy.force simp_prems) @ Intro.lookup_candidates ctxt concl)
                j st;
            fun premise_rules j st =
              rules_tac ctxt true for_values (#2 (Lazy.force premises)) j st;
            fun outside_rules j st =
              rules_tac ctxt false for_values (#2 (Lazy.force simp_prems)) j st;
            val as_they_stand =
              assume_tac ctxt APPEND' resolve_tac ctxt logic_facts APPEND'
              eresolve_tac ctxt @{thms FalseE} APPEND' premise_tac APPEND' outside_tac APPEND'
              literal_tac ctxt;
            val as_rules =
              if depth = 0 orelse flexible concl then K no_tac
              else
                let val below = lookup_tac (depth - 1) for_values
                in then_each premise_rules below APPEND' then_each outside_rules below end;
          in (as_they_stand APPEND' as_rules) i end);
    in
      (fn i => REPEAT_DETERM (match_tac ctxt @{thms simp_impliesI} i)) THEN'
      CSUBGOAL (fn (goal, i) => lookup_tac 2 (Term.is_schematic (Thm.term_of goal)) i)
    end);

(*HOL's unsafe solver with the facts in hand of the context where it runs among the
  premises of its simplifier, as lin_arith runs with the facts arith (lin_arith.ML,
  add_arith_facts); any other solver as it is.  So that solver, which resolves a subgoal
  with those premises, closes by a fact in hand a condition of a rule that the simplifier
  tries, and gives a variable that the rule has in its conditions alone its value; nothing
  else sees the facts there: no rewriting, no procedure, not arithmetic, and no solver that
  starts a search.  The premises of the simplifier come first, so a hypothesis in force
  instantiates such a variable before a fact in hand does, as in lookup_solver; the solver
  reads nothing of its simpset but the premises*)
fun with_facts_in_hand s =
  if Simplifier.eq_solver (s, Simpdata.unsafe_solver) then
    Simplifier.mk_solver (Simplifier.solver_name s) (fn ctxt =>
      Simplifier.solver
        (Simplifier.add_prems (Simplifier.prems_of ctxt @ Intro.lookup_table ctxt)
          (Simplifier.clear_simpset ctxt)) s)
  else s;

(*ctxt with one unsafe solver: final, then the unsafe solvers of ctxt, HOL's among them holding
  the facts in hand (with_facts_in_hand), as the simplifier tries them (generic_simp_tac: from
  the last of their list, up to the first that gives a state), the states of the two of one
  sequence; and with the subgoaler of Isabelle, asm_simp_tac, on the context with those in place
  of that one: on the conditions of the rules that the simplifier tries (solve_all_tac) final
  takes no part, so the simplifier rewrites as without final.  asm_simp_tac is the subgoaler of
  every simpset that Isabelle makes*)
fun with_final_solver final ctxt =
  let
    val (unsafe0, safe) = Simplifier.solvers ctxt;
    val unsafe = map with_facts_in_hand unsafe0;
    val solver =
      Simplifier.mk_solver (Simplifier.solver_name final) (fn ctxt' =>
        Simplifier.solver ctxt' final APPEND'
          FIRST' (map (Simplifier.solver ctxt') (rev unsafe)));
    fun without ctxt' =
      Simplifier.put_solvers
        (apply2 (maps (fn s => if Simplifier.eq_solver (s, solver) then unsafe else [s]))
          (Simplifier.solvers ctxt')) ctxt';
  in
    ctxt
    |> Simplifier.put_solvers ([solver], safe)
    |> Simplifier.set_subgoaler (Simplifier.asm_simp_tac o without)
  end;

(*the ready-made closings: none; the lookup alone; the simplifier (simplifier, below)*)
val no_closing: closing = {solver = Simplifier.mk_solver "nothing" (K (K no_tac)), bound = NONE};

val lookup_only: closing = {solver = lookup_solver, bound = NONE};



(** the rules on a goal **)

(*the entries whose rules give the proposition of a goal, literally: the goal is given once, for
  what is made of it to serve every entry*)
fun match ctxt trace prop =
  let val rule = Intro.match_rule ctxt {trace = trace} prop
  in fn entry => Option.map (pair entry) (rule entry) end;

(*Whether a rule can be used on a goal: an entry at its key that completion has not closed (32.3
  of CONCEPT_DESIGN_B_REASONING.md), or, at the concept distance 0 only (where a search at the
  distance 0 can leave its conditions), a rule about an arbitrary structure that the user
  declared safe, that gives the goal as it is written, or its form, and none of whose concept
  premises at that match is a goal under construction, as their forms tell; a premise is
  compared without its hypotheses, and one under parameters is not compared.  No rule is tried
  and no premise is proved; making a form runs the selector Simpset, which may start a search
  for a condition of an equation.  The goal is taken in beta-eta normal form, as run takes it*)
fun has_applicable_rule ctxt under_construction goal0 =
  let
    val goal = Envir.beta_eta_contract goal0;
    val thy = Proof_Context.theory_of ctxt;
    fun form_of prop = Option.map Intro.form_prop (Intro.form_of_goal ctxt prop);
    val forms = map_filter form_of under_construction;
    fun circular prem =
      Intro.is_concept_premise thy prem andalso
        let val fact = Logic.strip_assums_concl prem in
          not (Term.is_open fact) andalso
            (case form_of fact of SOME form => member (op aconv) forms form | NONE => false)
        end;
    val safe_lemmas =
      Intro.arbitrary_structure_rules ctxt
      |> filter (fn {safety, ...} => safety = Intro.Safe_By_User);
    fun at_distance_0 (_, {concept_distance, ...}: Intro.matched) =
      Lazy.force concept_distance = 0;
    fun usable prop =
      let
        val matching = Seq.map_filter (match ctxt false prop);
        fun not_circular (_, {premises, ...}: Intro.matched) = not (exists circular premises);
      in
        is_some (Seq.pull (Seq.filter not_circular
          (Seq.append (matching (Intro.unclosed_candidate_entry_seq ctxt prop))
            (Seq.filter at_distance_0 (matching (Seq.of_list safe_lemmas))))))
      end;
  in
    (*no form: no concept fact*)
    (case form_of goal of
      SOME form => usable goal orelse not (form aconv goal) andalso usable form
    | NONE => false)
  end;

(*how a goal is solved: by a rule of the table on it, or by a theorem F ==> W, from the form of
  a goal to the goal as it is written*)
datatype rule =
    Rule of {entry: Intro.entry, matched: Intro.matched}
  | Theorem of thm lazy;

(*F ==> W of the equation W == F, with the schematic variables of W as they are: resolution with
  a rule would raise their indexes, so that the theorem stated another goal, and F cannot be
  assumed where it has such variables*)
fun rule_from_form eq =
  let val (cW, cF) = Thm.dest_equals (Thm.cprop_of eq)
  in Thm.implies_elim (Thm.instantiate' [] [SOME cW, SOME cF] Drule.equal_elim_rule2) eq end;

(*the leap of a rule on a goal (5.4 of the search plan): none for a rule that the system marks
  as safe; else the concept distance, which is made only then, and 1 more for an unsafe rule*)
fun leap ({safety, ...}: Intro.entry) ({concept_distance, ...}: Intro.matched) =
  if safety = Intro.Safe_By_System then 0
  else Lazy.force concept_distance + (if safety = Intro.Unsafe then 1 else 0);

(*the wrapper of a concept premise and its fact: each !! gives a free variable of a new name,
  wherever it stands among the ==>, kept with the name of the binder.  The new name is the
  internal name of the binder's, fresh in names: the names of the free variables of what the
  search reads at its place and those it has given.  So it depends on nothing else of the
  context.  The free variables that reach the search otherwise (by rules of the simpset of the
  call, entries of the table, values of variables) are fixed in the context: in a proof body
  their names end in two underscores, elsewhere they are as written; a name made here ends in
  exactly one, so it is none of them (4.14 of the cache plan).  An internal name that ML fixes
  outside a proof body (Variable.variant_fixes) also ends in one and could be met; the names
  made here still depend only on the key and the path, so the cache is not touched by it*)
fun open_premise names prem =
  let
    fun strip (params, hyps) (\<^Const_>\<open>Pure.all T for \<open>Abs (x, _, body)\<close>\<close>) =
          let
            val x0 = (case Name.clean x of "" => "x" | x0 => x0);
            val x' = Unsynchronized.change_result names (Name.variant (Name.internal x0));
          in strip ((x0, (x', T)) :: params, hyps) (Term.subst_bound (Free (x', T), body)) end
      | strip (params, hyps) (\<^Const_>\<open>Pure.imp for hyp body\<close>) =
          strip (params, hyp :: hyps) body
      | strip (params, hyps) fact = ({params = rev params, hyps = rev hyps}: wrapper, fact);
  in strip ([], []) prem end;

(*schematic variables: of types, of terms*)
type variables = (indexname * sort) list * (indexname * typ) list;

fun variables_of ts : variables =
  (build (fold Term.add_tvars ts), build (fold Term.add_vars ts));
fun no_variables ((tvars, vars): variables) = null tvars andalso null vars;
fun meet ((tvars, vars): variables, (tvars', vars'): variables) =
  exists (member (op =) tvars') tvars orelse exists (member (op =) vars') vars;
fun more_variables ((tvars, vars): variables) ((tvars', vars'): variables) : variables =
  (union (op =) tvars tvars', union (op =) vars vars');
fun without ((tvars, vars): variables) ((tvars', vars'): variables) : variables =
  (subtract (op =) tvars tvars', subtract (op =) vars vars');

(*The variables that a rule leaves, those of its premises that are none of these, in sets: two
  of them are in one set where one premise has both, or a chain of premises links them.  The
  sets stand in the order in which the premises first have a variable of them*)
fun linked_sets these premises =
  let
    fun link prem sets =
      let val own = without these (variables_of [prem]) in
        (case filter (fn set => meet (set, own)) sets of
          [] => if no_variables own then sets else sets @ [own]
        | met as first :: _ =>
            let val joined = fold more_variables met own in
              sets |> map_filter (fn set =>
                if meet (set, first) then SOME joined
                else if meet (set, own) then NONE
                else SOME set)
            end)
      end;
  in fold link premises [] end;

(*what is asked for the values of a set of variables that a rule leaves: its conditions in the
  order of the rule, the premises of the rule with a variable of the set that are no concept
  premises; free: the set; watched: the concept premises of the rule with a variable of the
  set*)
type set = {conditions: term list, free: variables, watched: term list};

(*a solution of a set: the values of its variables, and what makes of its conditions at the
  values, in their order, the conditions closed*)
type valued = {values: typ TVars.table * term Vars.table, closed: term list -> cond list};

(*what the run for the values of a set gave: its solutions; stopped: of a condition of the set
  that stays open in a step, the condition with what the run says of it: that it reached a
  bound, where it did*)
type set_values = {solutions: valued list, stopped: cond -> cond};

(*A concept fact C' t' without a variable, where a fact in hand gives it along parent edges as
  the search reads them: an entry without premises of the table of ctxt at t' or at a term below
  the views at its head, matched on its own concept there.  The entry with the steps from it, and
  the theorem.  This is tried often and mostly finds nothing: match_rule runs where it says
  nothing of the facts that do not apply*)
fun fact_in_hand ctxt prop =
  let val thy = Proof_Context.theory_of ctxt in
    (case Intro.dest_fact thy prop of
      SOME (C', _, t') =>
        if no_variables (variables_of [prop]) then
          Concept_Package.below_views thy t' |> get_first (fn w =>
            Intro.entries_without_premises ctxt w |> get_first (fn entry =>
              let val (X, c, _) = the (Intro.dest_fact thy (Thm.concl_of (#rule entry))) in
                Intro.match_rule ctxt {trace = false}
                  (HOLogic.mk_Trueprop (Concept_Package.holds c w)) entry
                |> Option.mapPartial (fn {rule, ...}: Intro.matched =>
                  Concept_Package.steps_in_search thy (X, w) t'
                  |> find_first (fn (D, _) => D = C')
                  |> Option.map (fn (_, path) =>
                    ((entry, path),
                     Lazy.map
                       (Conv.fconv_rule Drule.beta_eta_conversion o
                         Concept_Package.by_steps thy path) rule)))
              end))
        else NONE
    | NONE => NONE)
  end;

(*The discharge at the match (5 of the item-rules plan).  A premise of a matched rule that a fact
  in hand gives (fact_in_hand) is discharged.  Such a premise is a goal that a step without a
  condition closes at effective distance 0, so it is no goal; the matched rule keeps the entry of
  the fact and the steps from it (discharged)*)
fun discharging ctxt (matched as {premises, rule, concept_distance, ...}: Intro.matched) =
  (case map_filter (fn prem => Option.map (pair prem) (fact_in_hand ctxt prem)) premises of
    [] => matched
  | given =>
      {premises = filter_out (AList.defined (op aconv) given) premises,
       rule =
        Lazy.map
          (Intro.discharge_prems
            (Option.map (Lazy.force o #2) o AList.lookup (op aconv) given))
          rule,
       concept_distance = concept_distance, discharged = map (#1 o #2) given});

(*a step that closes its goal at once: no goal, and every condition holds as it is written*)
fun closes_at_once ({premises, ...}: ('g, 'r, cond) Kernel.step) =
  forall (fn Kernel.Subgoal _ => false | Kernel.Condition c => holds c) premises;

fun goals_of ({premises, ...}: ('g, 'r, 'c) Kernel.step) =
  map_filter (fn Kernel.Subgoal g => SOME g | Kernel.Condition _ => NONE) premises;

(*a closing that would have to run, where only what a search has found is asked*)
exception Unknown_Closing;

(*The numeral writing of a term (CONCEPT_SKELETON_MATCHING_PLAN.md 11.4): each natural number
  written with Suc over 0, 1 or a numeral becomes a numeral, by fixed rules, not those of a
  simpset of the user or of the call.  Each step removes a Suc or a numeral One, or adds One to
  a binary numeral by recursion on its digits, so the rewriting ends.  t == its numeral writing;
  none where t has neither Suc nor numeral One*)
val numeral_ss =
  simpset_of (put_simpset HOL_basic_ss \<^context>
    |> Simplifier.add_simps @{thms One_nat_def [symmetric] Suc_1 Suc_numeral numeral_One
      add_num_simps(1) add_num_simps(4) add_num_simps(7)});

fun numeral_writing ctxt t =
  if Term.exists_subterm
      (fn Const (\<^const_name>\<open>Suc\<close>, _) => true
        | Const (\<^const_name>\<open>numeral\<close>, _) $ Const (\<^const_name>\<open>Num.One\<close>, _) => true
        | _ => false) t
  then SOME (Simplifier.rewrite (put_simpset numeral_ss ctxt) (Thm.cterm_of ctxt t))
  else NONE;

(*Of an argument equation v = u, the goal's side v and the rule's u, that comparisons 1 and 2
  leave open (CONCEPT_SKELETON_MATCHING_PLAN.md 11.4).  to_closing: whether the closing takes
  it: where v has a variable that goal_variable counts (in the search a free variable, a
  parameter of the goal's wrapper being one), and u a free or a schematic variable.
  same_numerals: any other, closed where v and u have the same numeral writing, that of v as
  numeral_of gives it; none where they differ.  may_close: whether one of the two takes it;
  where none does, the rule gives no step*)
fun to_closing goal_variable eq =
  let val (v, u) = HOLogic.dest_eq (HOLogic.dest_Trueprop eq) in
    Term.exists_subterm goal_variable v andalso
    Term.exists_subterm (fn a => is_Free a orelse is_Var a) u
  end;

fun same_numerals ctxt numeral_of eq =
  let
    val (v, u) = HOLogic.dest_eq (HOLogic.dest_Trueprop eq);
    fun written t = the_default (Thm.reflexive (Thm.cterm_of ctxt t));
  in
    (*where neither side has a numeral writing, the two as written, with a theorem only where
      they are one: comparison 1 has not always compared them, as it can fail where the rule's
      term is no higher-order pattern*)
    (case (numeral_of v, numeral_writing ctxt u) of
      (NONE, NONE) =>
        if v aconv u then SOME (Intro.obj_eq (Thm.reflexive (Thm.cterm_of ctxt v))) else NONE
    | (nv, nu) =>
        Option.map Intro.obj_eq (Concept_Type.join_converted (written v nv, written u nu)))
  end;

fun may_close ctxt goal_variable numeral_of eq =
  to_closing goal_variable eq orelse is_some (same_numerals ctxt numeral_of eq);

(*The entries that the goal through value arguments tries (11.4 of the plan): no writing of a
  source that already has a literal step on the goal, neither the source nor its shape; of the
  other sources, none whose forms leave an equation open and that has a shape, which is tried
  in its place.  The shape of a source is the one that the record of simplified shapes names,
  the one written last; an earlier simplified shape stays in the table as an entry of its
  source, and is tried as any entry without a shape.  literal: the rules of the entries that
  match the goal literally.  Of the rule of an entry and the forms of its argument equations,
  whether it is tried*)
fun tried_through_values ctxt literal =
  let
    val shape = Intro.simplified_shape ctxt;
    fun with_shape rule = let val p = Intro.canonical (Thm.prop_of rule) in (p, shape p) end;
    val written =
      Lazy.lazy (fn () => maps ((fn (p, s) => p :: the_list s) o with_shape) (literal ()));
    fun stepped p = member (op aconv) (Lazy.force written) p;
  in
    fn (rule, forms) =>
      let val (p, s) = with_shape rule in
        not (stepped p) andalso
        (case s of
          SOME p' => not (stepped p') andalso forall is_some forms
        | NONE => true)
      end
  end;

(*The rules tried on a goal, in their order, each entry with what matching makes of it, told
  whether the entry is at the key of the goal: at_key, entries at the key of the goal; after
  them, read where they are asked for, the rules about an arbitrary structure.  What else the
  search tries on it is the goal of its form, and the goal through value arguments (steps)*)
fun rules_on ctxt matching at_key =
  (Seq.map_filter (matching true) at_key,
   fn () => map_filter (matching false) (Intro.arbitrary_structure_rules ctxt));

(*The steps on a goal that has been told.  Tried through its form only: the one step from the
  goal of its form.  Else the rules on the goal as it is written, of the concept C on the
  structure t, and after them, where the form differs from the goal, the step from the goal of
  its form.  A concept premise of a rule becomes a goal, which comes from this one; it stays at
  the distance of the goal where the goal, with what t presupposes, gives it along parent edges
  (5.3 of the search plan).  Every other premise is a condition.  A step with a condition has a
  trying: where the search needs its outcome, close tries to close each condition in the
  situation of the step under the hypotheses in force at the goal, up to the first that stays
  open.  Where what this search has found of those closings already gives the outcome
  (close_known), the trying is that outcome from the match on.  The kernel makes the steps
  once for an entry, in the situation in which the entry is first entered; what a closing
  gives depends on that situation.

  A rule may leave variables: those of its premises that the goal does not have.  Where values
  is given, each set of them that has conditions is asked for its values under the hypotheses
  in force at the goal: the solutions, each with its values and with what makes of the
  conditions of the set at the values, in their order, the conditions closed; a condition of
  the set that stays open in a step says what the run says of it.  A solution at which a
  premise of the rule is the goal itself is dropped, as match_rule drops a rule.  A set with a
  concept premise is asked at the match, in the situation of the step.  For each choice of one
  solution of every such set that has had one, the rule gives a step with values: the rule at
  the values, the conditions of those sets closed, and each concept premise with a variable of
  those sets a goal that must be solved without conditions.  made is told their number before
  they are made.  The step without values follows them, unless there is a step with values and
  no concept premise has a variable of those sets: what such a step leaves is a part of what
  the step without values leaves.  A set without a concept premise is asked once for the rule,
  by the first of its steps' tryings that runs, the others sharing that run: it takes the first
  solution of each set and counts as one goal of the call where one has a solution.

  Of a goal that must be solved without conditions, a step that leaves a condition is dropped,
  and every goal that comes from it must be solved without conditions too.

  discharged takes the premises that facts in hand give off a matched rule (discharging).  The
  first step that closes the goal at once, with no goal and its conditions holding as they are
  written, is the only step of the goal: its solution leaves nothing, and every other solution
  leaves at least that, so the kernel would drop the others before they told a goal; left out,
  those with goals judge no depth for the cache.  The rules about an arbitrary structure, whose
  conclusions have a variable for the structure, are entries under a key of their own, matched
  after those at the key of the goal, so only where no step of these closes the goal at once.
  Otherwise the steps come in this order: those without goals; those with goals; the step from
  the goal of the form; for a goal that is its own form and has a value argument, the step from
  the goal through value arguments (CONCEPT_SKELETON_MATCHING_PLAN.md 2.3).  That goal has the
  steps of the entries that tried_through_values keeps of those that match it at its structure
  positions alone (Intro.match_entry, 2.1, 2.2, 2.4), with in_form, which makes forms in the
  situation of the step, and the goal's side in its simplified writing (simplified_writing),
  except for a goal that from_simp says comes from simp (11.4).  A rule gives steps only where
  closed_equations closes all of its argument equations, which are closed conditions of its
  steps*)
fun steps
    {close, close_known, memo_empty, values, equations, in_form, simplified_writing, from_simp,
      made, discharged, trace} ctxt
    names situation (goal as {prop, ...}: goal) =
  let
    val {source = {form, from_form, ...}, around} = told_of goal;
    val thy = Proof_Context.theory_of ctxt;
    val (C, _, t) = the (Intro.dest_fact thy prop);
    val unconditional = #unconditional goal;
    val is_concept = Intro.is_concept_premise thy;
    (*the distance is kept at a premise that the goal, with what its term presupposes,
      gives along parent edges (5.3 of the search plan)*)
    val given = (C, t) :: Concept_Package.presupposed thy t;
    (*the situation of a trying: that of the step, where a mark that a closing meets counts*)
    val trying_situation =
      {dist = #dist situation, steps = #steps situation, under_way = #under_way situation,
       register = K (K true)}: goal Kernel.situation;

    (*the premises of a step of a rule as it is matched, numbered as the rule has them: one that
      closed has by its number is that condition, also where a value makes a concept fact of it;
      of the others, a concept premise is a goal, and a condition is as it is written.  at_value:
      whether the premise of a number has a variable of a set with values*)
    fun premises way closed at_value prems =
      prems |> map_index (fn (i, prem) =>
        (case AList.lookup (op =) closed i of
          SOME c => Kernel.Condition c
        | NONE =>
            if is_concept prem then
              let
                val (wrapper, fact) = open_premise names prem;
                val (C', _, t') = the (Intro.dest_fact thy fact);
                val keeps =
                  given |> exists (fn fact =>
                    member (op =) (Concept_Package.given_in_search thy fact t') C');
              in
                Kernel.Subgoal
                  (goal_of way (unconditional orelse at_value i) around wrapper fact, keeps)
              end
            else Kernel.Condition (written around prem)));

    (*The conditions of a step as its trying closes them, by close', in the situation of the
      trying, in their order, up to the first that stays open; closed: by number, the
      conditions closed before, each at its position also where a value makes a concept fact of
      it; stopped: what the run of the set of a condition says of it where it stays open*)
    fun tried_conditions close' way closed stopped prems =
      let
        fun make [] _ = []
          | make ((i, prem) :: prems) trying =
              (case AList.lookup (op =) closed i of
                SOME c => c :: make prems trying
              | NONE =>
                  if is_concept prem then make prems trying
                  else
                    let
                      val c =
                        stopped i
                          (if trying then close' trying_situation way around prem
                           else written around prem);
                    in c :: make prems (trying andalso holds c) end);
      in make (map_index I prems) true end;

    (*the numeral writings of the goal's value arguments, each made once for the goal*)
    val goal_numeral = Termtab.apply_unsynchronized_cache (numeral_writing ctxt);

    (*closed conditions, each as its rule writes it, at values found later for variables that
      the closing has left; the hypotheses in force have none of these variables*)
    fun closed_at inst =
      let
        val cinst = Lazy.lazy (fn () => Concept_Type.certify ctxt inst);
        val normal = Conv.concl_conv (length (#hyps around)) Drule.beta_eta_conversion;
        fun at_inst th = Conv.fconv_rule normal (Thm.instantiate (Lazy.force cinst) th);
      in
        fn c as {cond, closed, how, ...}: cond =>
          let val cond' = Envir.beta_eta_contract (Term_Subst.instantiate inst cond) in
            if cond' aconv cond then c
            else
              {cond = cond', simp = NONE, closed = Option.map at_inst closed, how = how,
               around = around}
          end
      end;

    (*The argument equations w = u of a matched rule, its first premises, one for each of forms
      (CONCEPT_SKELETON_MATCHING_PLAN.md 2.1, 2.2, 11.4): those that forms has a theorem of,
      closed by it.  Of the others, those that to_closing takes, a free variable counting on the
      goal's side, are closed at the match in the situation of the step, by equations; the rest
      by same_numerals.  Matching (may_close, with to_closing and same_numerals at the same
      arguments as here) has let through only rules whose open equations one of the two takes.
      The rule at the values that the run of equations gives, and by number, the equations
      closed.  None where one stays open, or where a premise is the goal itself at the values:
      the rule gives no step.  The discharge at the match comes after, so it takes the premises
      that have these values*)
    fun closed_equations way (matched: Intro.matched) forms =
      let
        val numbered = map_index I (take (length forms) (#premises matched)) ~~ forms;
        val open_eqs = map_filter (fn (eq, NONE) => SOME eq | _ => NONE) numbered;
        (*the condition of the argument equation i closed by th, at inst*)
        fun closed_cond inst (matched': Intro.matched) (i, th) =
          let
            val c = nth (#premises matched') i;
            val th' =
              if TVars.is_empty (#1 inst) andalso Vars.is_empty (#2 inst) then th
              else
                Thm.instantiate (Concept_Type.certify ctxt inst) th
                |> Conv.fconv_rule Drule.beta_eta_conversion;
            val hyps = map (Thm.cterm_of ctxt) (#hyps around);
            val closed =
              Concept_Type.stating (Thm.cterm_of ctxt (Logic.list_implies (#hyps around, c)))
                (Drule.implies_intr_list hyps th');
          in
            (i, {cond = c, simp = NONE, closed = SOME closed, how = NONE, around = around}: cond)
          end;
        val (to_close, to_compare) = List.partition (to_closing is_Free o #2) open_eqs;
        val compared =
          fold_rev (fn (i, eq) => Option.mapPartial (fn ths =>
              Option.map (fn th => (i, th) :: ths) (same_numerals ctxt goal_numeral eq)))
            to_compare (SOME []);
      in
        compared |> Option.mapPartial (fn compared_eqs =>
          equations situation way around (variables_of [prop]) to_close
          |> Option.mapPartial (fn (inst as (instT, insts), closed_eqs) =>
            let
              val matched' =
                if TVars.is_empty instT andalso Vars.is_empty insts then matched
                else Intro.instantiate_matched ctxt inst matched;
              val by_theorems =
                map (closed_cond inst matched')
                  (map_filter (fn ((i, _), th) => Option.map (pair i) th) numbered @
                    compared_eqs);
              val closed = closed_eqs @ by_theorems;
            in
              if exists (fn prem => prem aconv prop) (#premises matched') then NONE
              else SOME (matched', closed)
            end))
      end;

    (*the steps of a matched rule; closed0: by number, the argument equations closed*)
    fun closed_rule_steps (entry: Intro.entry, matched0: Intro.matched, closed0) =
      let
        val matched = discharged matched0;
        (*the way of the goals and the searches that a step of the rule starts*)
        val way = entry :: #way goal;

        (*The sets of the variables that the rule leaves that have conditions, each with the
          numbers of its conditions, of its concept premises, the set, and what says whether a
          solution makes a premise of it the goal itself.  A premise has the variables of one
          set only, so whether it is the goal itself at the values is read at one solution.  A
          set with a concept premise runs at the match: its values decide the goals of the
          steps.  One without runs in the trying*)
        val (at_match, in_trying) =
          (case values of
            NONE => ([], [])
          | SOME _ =>
              let
                (*the argument equations, closed, are in no set*)
                val numbered =
                  filter_out (AList.defined (op =) closed0 o #1) (map_index I (#premises matched));
              in
                linked_sets (variables_of [prop]) (map #2 numbered)
                |> map_filter (fn free =>
                  let
                    val own = filter (fn (_, prem) => meet (free, variables_of [prem])) numbered;
                    val (concepts, conditions) = List.partition (is_concept o #2) own;
                    val set: set =
                      {conditions = map #2 conditions, free = free, watched = map #2 concepts};
                    fun circular ({values, ...}: valued) =
                      own |> exists (fn (_, prem) =>
                        Envir.beta_eta_contract (Term_Subst.instantiate values prem) aconv
                          prop);
                  in
                    if null conditions then NONE
                    else SOME (map #1 conditions, map #1 concepts, set, circular)
                  end)
                |> List.partition (not o null o #2)
              end);
        (*the run of a set in a situation: the numbers of its conditions and of its concept
          premises, what it gave, what it says, whether it gave no solution*)
        fun run_set run situation' (conditions, concepts, set, circular) =
          let val {solutions, stopped}: set_values = run situation' way around set in
            (conditions, concepts, filter_out circular solutions, stopped, null solutions)
          end;
        (*what the run of the set of a condition says of it*)
        fun stopped_of ran other i =
          (case find_first (fn (conditions, _, _, _, _) => member (op =) conditions i) ran of
            SOME (_, _, _, stopped, _) => stopped
          | NONE => other i);
        (*The rule at one solution of each set of a choice, the sets sharing no variable: the
          matched rule at the values, and its closed conditions: those of the sets as the runs
          closed them, and those closed before at the values too, since an argument equation may
          have left a variable of a set*)
        fun at_values (matched': Intro.matched, closed) choice =
          let
            val inst =
              fold (fn (_, {values = (instT, inst), ...}: valued) => fn (accT, acc) =>
                  (TVars.fold TVars.add instT accT, Vars.fold Vars.add inst acc))
                choice (TVars.empty, Vars.empty);
            val matched'' = Intro.instantiate_matched ctxt inst matched';
            val closed' =
              choice |> maps (fn (conditions, {closed, ...}: valued) =>
                conditions ~~ closed (map (nth (#premises matched'')) conditions));
          in (matched'', closed' @ map (apsnd (closed_at inst)) closed) end;
        (*The runs of the sets without a concept premise, once for the rule however many steps
          it gives, in the situation of the trying: the first solution of each set that has one,
          and what the runs say.  Where one has a solution, they count as one goal of the call.
          Forced inside a trying only*)
        val runs_of_tryings =
          Lazy.lazy (fn () =>
            (case (values, in_trying) of
              (SOME run, _ :: _) =>
                let
                  val ran = map (run_set run trying_situation) in_trying;
                  val choice =
                    ran |> map_filter (fn (conditions, _, solution :: _, _, _) =>
                        SOME (conditions, solution)
                      | _ => NONE);
                  val _ = if null choice then () else made way 1;
                in (choice, ran) end
            | _ => ([], [])));
        (*The trying as what this search already knows makes it, without running: closed by
          close_known, which knows only what this search has found of a closing, and gives up
          at the first closing that would have to run; none where the trying has runs for
          values, or the search has found nothing yet*)
        fun known matched' closed stopped =
          if not (null in_trying) orelse memo_empty () then NONE
          else
            SOME
              (Rule {entry = entry, matched = matched'},
               tried_conditions close_known way closed stopped (#premises matched'))
            handle Unknown_Closing => NONE;
        fun step matched' closed stopped at_value : (goal, rule, cond) Kernel.step =
          let
            fun trying () =
              let
                val (choice, ran) = Lazy.force runs_of_tryings;
                val (matched'', closed') =
                  if null choice then (matched', closed) else at_values (matched', closed) choice;
              in
                (Rule {entry = entry, matched = matched''},
                 tried_conditions close way closed' (stopped_of ran stopped) (#premises matched''))
              end;
          in
            {rule = Rule {entry = entry, matched = matched'},
             premises = premises way closed at_value (#premises matched'),
             leap = leap entry matched',
             tried =
               if forall is_concept (#premises matched') then NONE
               else
                 SOME
                   (case known matched' closed stopped of
                     SOME outcome => Lazy.value outcome
                   | NONE => Lazy.lazy trying),
             after_unconditional = false}
          end;

        (*the step at one solution of each set run at the match*)
        fun with_values stopped at_value choice =
          let val (matched', closed) = at_values (matched, closed0) choice
          in step matched' closed stopped at_value end;

        val ran = (case values of SOME run => map (run_set run situation) at_match | NONE => []);
        val stopped = stopped_of ran (K I);
        fun without_values () = step matched closed0 stopped (K false);
      in
        (*the sets that have had a solution*)
        (case filter_out #5 ran of
          [] => [without_values ()]
        | sets =>
            let
              val reached = maps #2 sets;
              val _ = made way (fold (Integer.mult o length o #3) sets 1);
              val choices =
                fold_rev (fn (conditions, _, solutions, _, _) => fn rest =>
                    solutions |> maps (fn solution => map (cons (conditions, solution)) rest))
                  sets [[]];
              val valued = map (with_values stopped (member (op =) reached)) choices;
            in
              if null reached andalso not (null valued) then valued
              else valued @ [without_values ()]
            end)
      end;

    fun rule_steps (entry, matched) = closed_rule_steps (entry, matched, []);

    (*the steps of a matched rule whose first premises are argument equations, where they
      close*)
    fun value_rule_steps (entry: Intro.entry, matched: Intro.matched, forms) =
      (case closed_equations (entry :: #way goal) matched forms of
        NONE => []
      | SOME (matched', closed0) => closed_rule_steps (entry, matched', closed0));

    (*from the form of a goal to the goal as it is written, where the two differ: after the
      steps of the rules, with the goal of the form at the distance of the goal*)
    val through_form =
      (case from_form of
        SOME {equation, ...} =>
          [{rule = Theorem (Lazy.map rule_from_form equation),
            premises = [Kernel.Subgoal (form_goal goal form around, true)], leap = 0,
            tried = NONE, after_unconditional = false}]
      | NONE => []);
    (*from the goal through value arguments to the goal, after all other steps, with that goal at
      the distance of the goal, its branch after those without conditions: where the goal is its
      own form, has a value argument, and an entry may match it at its structure positions
      alone, one that the structure query of the nets gives and the literal read does not
      (Intro.structure_beyond), or, where the nets are not exact, one of the literal read whose
      literal match failed (literal_failed).  Made only where no step closes the goal at once*)
    fun to_values literal_failed =
      if is_some from_form orelse null (Intro.value_args thy t) orelse
        not (literal_failed orelse Intro.structure_beyond ctxt prop)
      then []
      else
        [{rule = Theorem (Lazy.lazy (fn () => Thm.trivial (Thm.cterm_of ctxt prop))),
          premises = [Kernel.Subgoal (goal_through_values goal form around, true)], leap = 0,
          tried = NONE, after_unconditional = true}];

    val at_once = Option.map single o find_first closes_at_once;
    (*the steps of the rules in their order, up to the first that closes the goal at once: that
      one alone, as at_once gives of all of them, or all of them where none does; the rules
      after its rule are not read*)
    fun until_at_once steps_of rules steps =
      (case Seq.pull rules of
        NONE => (NONE, rev steps)
      | SOME (rule, rules') =>
          let val steps' = steps_of rule in
            (case at_once steps' of
              SOME only => (SOME only, [])
            | NONE => until_at_once steps_of rules' (rev steps' @ steps))
          end);
    fun in_order steps =
      let val (without_goals, with_goals) = List.partition (null o goals_of) steps
      in without_goals @ with_goals end;
  in
    if #through_values goal then
      let
        (*the entries that match the goal at its structure positions and not literally, none
          with an argument equation left open that goes to no closing and same_numerals does not
          close*)
        val matching =
          Intro.match_entry ctxt
            {trace = false, in_form = SOME (fn entry => in_form situation (entry :: #way goal)),
             goal_side =
              if from_simp goal then NONE
              else SOME (fn entry => simplified_writing situation (entry :: #way goal)),
             may_close = may_close ctxt is_Free goal_numeral}
            prop;
        fun by_values entry =
          (case matching entry of
            Intro.Structure {matched, forms} => SOME (entry, matched, forms)
          | _ => NONE);
        val tried =
          tried_through_values ctxt (fn () =>
            Seq.list_of (Intro.candidate_entry_seq ctxt prop)
            |> filter (is_some o Intro.match_rule ctxt {trace = false} prop) |> map #rule);
      in
        (case
          until_at_once value_rule_steps
            (Seq.filter (fn (entry: Intro.entry, _, forms) => tried (#rule entry, forms))
              (Seq.map_filter by_values (Intro.structure_entry_seq ctxt prop))) []
         of
          (SOME only, _) => only
        | (NONE, of_entries) => in_order of_entries)
      end
    else
      (case from_form of
        SOME {only = true, ...} => through_form
      | _ =>
          let
            (*Under trace the key is read in full and matched before any step is made, so that
              each rule that does not apply says why (15.2); steps are made of the same rules as
              without it.  literal_failed: whether an entry at the key of the literal read
              failed its literal match; under trace only the entries of the literal read count*)
            val matching =
              Intro.match_entry ctxt
                {trace = trace, in_form = NONE, goal_side = NONE, may_close = K true} prop;
            val literal_failed = Unsynchronized.ref false;
            val literal_read =
              Lazy.lazy (fn () => Seq.list_of (Intro.candidate_entry_seq ctxt prop));
            fun read_literally (entry: Intro.entry) =
              not trace orelse
                exists (fn (e: Intro.entry) => Thm.eq_thm_prop (#rule e, #rule entry))
                  (Lazy.force literal_read);
            fun literal at_key entry =
              (case matching entry of
                Intro.Literal matched => SOME (entry, matched)
              | Intro.Not_Literal =>
                  (if at_key andalso read_literally entry then literal_failed := true else ();
                   NONE)
              | _ => NONE);
            val (at_key, about_any_structure) =
              if trace then
                rules_on ctxt literal (Seq.of_list (Intro.entries_for ctxt prop))
                |>> (Seq.of_list o Seq.list_of)
              else rules_on ctxt literal (Intro.candidate_entry_seq ctxt prop);
          in
            (case until_at_once rule_steps at_key [] of
              (SOME only, _) => only
            | (NONE, of_entries) =>
                let val all = of_entries @ maps rule_steps (about_any_structure ()) in
                  (case at_once all of
                    SOME only => only
                  | NONE => in_order all @ through_form @ to_values (! literal_failed))
                end)
          end)
  end;



(** derivations **)

(*hyp_simp: the equation of a hypothesis of a wrapper to what selector_equation makes of it,
  where that differs.  A hypothesis gets it where a condition below its wrapper, at any depth,
  stays open: only then is the hypothesis shown to the user*)
fun derivation_of hyp_simp ({top, goals}: (goal, rule, cond) Kernel.derivation)
    : Intro.derivation =
  let
    (*the numbers of the goals that leave a condition open*)
    fun leaves_open set (Kernel.Subgoal (_, n)) = Inttab.defined set n
      | leaves_open _ (Kernel.Condition c) = not (holds c);
    val open_goals =
      Inttab.build (goals |> Inttab.fold (fn (n, {solutions, ...}) => fn set =>
        set |> exists (exists (leaves_open set) o #premises) solutions ? Inttab.insert_set n));
    fun premise (Kernel.Subgoal ({wrapper = {params, hyps}, ...}: goal, n)) =
          let fun simp h = if Inttab.defined open_goals n then hyp_simp h else NONE in
            Intro.Concept
             {params = params, hyps = map (fn h => {hyp = h, simp = simp h}) hyps, goal = n}
          end
      | premise (Kernel.Condition c) = Intro.Remaining (intro_cond c);
    fun solution {rule = Rule {entry, matched}, premises} =
          Intro.Solution
           {entry = SOME entry, rule = #rule matched, discharged = #discharged matched,
            premises = map premise premises}
      | solution {rule = Theorem th, premises} =
          Intro.Solution
           {entry = NONE, rule = th, discharged = [], premises = map premise premises};
    fun solved {goal, solutions} = {goal = #prop goal, solutions = map solution solutions};
  in {top = top, goals = Inttab.map (K solved) goals} end;

(*whether a derivation shows a hypothesis of a wrapper, or a condition that stays open,
  otherwise than its rule writes it*)
fun shows_otherwise ({goals, ...}: Intro.derivation) =
  let
    fun premise (Intro.Concept {hyps, ...}) = exists (is_some o #simp) hyps
      | premise (Intro.Remaining c) = is_some (#simp c) andalso not (holds (of_intro c));
    fun solution (Intro.Solution {premises, ...}) = exists premise premises;
  in Inttab.exists (exists solution o #solutions o #2) goals end;

(*f on the solutions of a derivation: with the parameters in force at their goal, the goal, and
  the solution.  A solution comes before those of its premises, which are taken in their order;
  the solutions of one number come once, at the first premise that has it*)
fun fold_solutions f ({top, goals}: Intro.derivation) =
  let
    fun goal params n (seen, x) =
      if Inttab.defined seen n then (seen, x)
      else
        let val {goal = prop, solutions} = the (Inttab.lookup goals n)
        in fold (solution params prop) solutions (Inttab.insert_set n seen, x) end
    and solution params prop (sol as Intro.Solution {premises, ...}) =
      apsnd (f params prop sol) #> fold (premise params) premises
    and premise params (Intro.Concept {params = more, goal = n, ...}) = goal (params @ more) n
      | premise _ (Intro.Remaining _) = I;
  in fn x => #2 (goal [] top (Inttab.empty, x)) end;



(** the conditions for the user **)

(*a derivation as the kernel cleans it: a premise that is a goal is its wrapper, with the
  hypotheses as they are shown; around the top goal stands none*)
fun kernel_of ({top, goals}: Intro.derivation) : (wrapper, unit, cond) Kernel.derivation =
  let
    fun premise (Intro.Concept {params, hyps, goal}) =
          Kernel.Subgoal ({params = params, hyps = map Intro.shown_hypothesis hyps}, goal)
      | premise (Intro.Remaining c) = Kernel.Condition (of_intro c);
    fun solution (Intro.Solution {premises, ...}) = {rule = (), premises = map premise premises};
    fun solved {goal = _, solutions} = {goal = no_wrapper, solutions = map solution solutions};
  in {top = top, goals = Inttab.map (K solved) goals} end;

(*What a search finds.  closed: the conditions of the derivation that the closing of the call
  has closed at the end of the search, each by the theorem H1 ==> ... ==> Hn ==> the
  proposition for the user, the Hi the premises in force where the search started*)
type found = {derivation: Intro.derivation, closed: thm list};

(*whether the theorem of a closing is that of a proposition, which by_closing makes of it*)
fun closes prop th =
  let val n = Thm.nprems_of th - Logic.count_prems prop
  in n >= 0 andalso funpow n (#2 o Logic.dest_implies) (Thm.prop_of th) aconv prop end;

(*the proposition prop from the theorem of its closing, whose first premises are the hypotheses
  in force: these assumed*)
fun by_closing prop th = Thm.assume_prems (Thm.nprems_of th - Logic.count_prems prop) th;

(*Whether one choice of terms for the schematic variables of the propositions ts makes each of
  them one of props, by pattern matching.  The variables of fixed, and every type variable,
  stand for themselves: each starts bound to itself, and Pattern.match compares with the term of
  a variable up to eta.  The propositions that share variables still without a term, directly or
  through others, are matched together, each time the one first that fewest of props can be, and
  apart from the rest: the tries multiply only among them*)
fun matches_among thy fixed props ts =
  let
    fun without_term (_, tenv) t = filter_out (Vartab.defined tenv) (Term.add_var_names t []);
    (*each group with these variables of its propositions*)
    fun groups env ts =
      fold_rev (fn t => fn groups =>
        let
          val vs = without_term env t;
          val (linked, others) =
            List.partition (fn (vs', _) => exists (member (op =) vs) vs') groups;
        in (fold (union (op =) o #1) linked vs, t :: maps #2 linked) :: others end) ts [];
    fun envs_of env t = map_filter (fn prop => try (Pattern.match thy (t, prop)) env) props;
    fun all env ts = forall (together env o #2) (groups env ts)
    and together env ts =
      let val tried = sort (int_ord o apply2 (length o #1)) (map (`(envs_of env)) ts)
      in exists (fn env' => all env' (map #2 (tl tried))) (#1 (hd tried)) end;
    (*each of these variables bound to itself*)
    val themselves =
      (Vartab.build (fold Term.add_tvars ts [] |> fold (fn (ai, S) =>
         Vartab.update (ai, (S, TVar (ai, S))))),
       Vartab.build (fold Term.add_vars fixed [] |> fold (fn (xi, T) =>
         Vartab.update (xi, (T, Var (xi, T))))));
  in all themselves ts end;

(*The literals of a conjunction without the redundant branches of its disjunctions.  A branch b
  is redundant beside another branch c of its disjunction where one choice of terms for the
  variables of c makes each literal of c, as its proposition, one of b: pattern matching of the
  whole branch, since a variable is one term in all that its solution leaves.  Of two that are
  so beside each other the earlier stays.

  A type variable always stands for itself: a term can be chosen by cases (if P then s else t,
  at every type of sort type; a variable of any other type is matched all the same), so that c
  holds at some terms wherever b or c does, but a type cannot, and without b the user would have
  more to prove.  A variable stands for itself where it stands around the disjunction too: in
  around, in a literal beside it, or in a hypothesis of a wrapper around it.  One that only
  another branch has too does not: where b holds, no other branch is needed.

  Under a wrapper with parameters (params: those of all the wrappers around) an alternative is
  chosen for each value of them, but a variable is one term for all values.  So no term speaks
  of a parameter.  Where c speaks of one, b gives c only at the values at which b holds, and at
  the others another branch may be needed: then the variables of the literals of c that speak of
  a parameter, and those of the other branches, stand for themselves too.  For the same reason
  those of the other branches do so inside a branch*)
fun without_redundant thy =
  let
    val props = map literal_prop;
    fun each_with_others xs = map_index (fn (i, x) => (x, nth_drop i xs)) xs;

    fun conj params around lits =
      each_with_others lits |> maps (fn (lit, others) => literal params (props others @ around) lit)
    and literal _ _ (lit as Kernel.Cond _) = [lit]
      | literal params around (Kernel.Under (w as {params = params', hyps}: wrapper, lit)) =
          map (fn lit' => Kernel.Under (w, lit')) (literal (params @ params') (hyps @ around) lit)
      | literal params around (Kernel.Or branches) =
          let
            fun inside (b, others) =
              conj params (if null params then around else maps props others @ around) b;
            fun speaks t = exists (fn (_, v) => Logic.occs (Free v, t)) params;
            (*each as a proposition under the parameters: so no term for a variable speaks of one*)
            val bound = map (Intro.under {params = params, hyps = []});
            (*others: the branches beside b and c*)
            fun redundant b (c, others) =
              let
                val ts = props c;
                val of_params = filter speaks ts;
                val fixed =
                  if null of_params then around else of_params @ maps props others @ around;
              in matches_among thy fixed (bound (props b)) (bound ts) end;
            (*from the last branch on, each beside those that are still there*)
            fun needed [] later = later
              | needed (b :: earlier) later =
                  needed earlier
                    (if exists (redundant b) (each_with_others (earlier @ later)) then later
                     else b :: later);
          in
            (case needed (rev (map inside (each_with_others branches))) [] of
              [b] => b
            | bs => [Kernel.Or bs])
          end;
  in conj [] end;

(*Values stored by sets of numbers, a set as its ordered list.  value_within sets xs: the value
  of a stored set that is a part of xs, if there is one; a stored set is followed only as long as
  its numbers are among xs*)
datatype 'a by_set = By_Set of 'a option * 'a by_set Inttab.table;

val no_sets = By_Set (NONE, Inttab.empty);

fun update_set [] y (By_Set (_, longer)) = By_Set (SOME y, longer)
  | update_set (x :: xs) y (By_Set (here, longer)) =
      By_Set (here, Inttab.map_default (x, no_sets) (update_set xs y) longer);

fun value_within (By_Set (SOME y, _)) _ = SOME y
  | value_within _ [] = NONE
  | value_within (sets as By_Set (_, longer)) (x :: xs) =
      (case Option.mapPartial (fn sets' => value_within sets' xs) (Inttab.lookup longer x) of
        NONE => value_within sets xs
      | found => found);

(*for tests, where one is put: a counter of the goals that tidy walks (rule 3)*)
structure Walked_Counter = Proof_Data
(
  type T = int Unsynchronized.ref option;
  fun init _ = NONE;
);

fun count_walked_for_tests counter = Walked_Counter.put (SOME counter);

(*R from the theorems of P | Q, P ==> R and Q ==> R*)
fun disj_elim th thP thQ =
  let
    val (P, Q) = Thm.dest_binop (HOLogic.dest_judgment (Thm.cprop_of th));
    val R = HOLogic.dest_judgment (Thm.dest_arg (Thm.cprop_of thP));
  in
    Drule.implies_elim_list
      \<^instantiate>\<open>P and Q and R in
        lemma (open) \<open>P \<or> Q \<Longrightarrow> (P \<Longrightarrow> R) \<Longrightarrow> (Q \<Longrightarrow> R) \<Longrightarrow> R\<close> by (rule disjE)\<close>
      [th, thP, thQ]
  end;

(*The conditions that a derivation leaves, made simpler (4.3 of the search plan), without
  those that are closed and, among the others, without the redundant branches
  (without_redundant), each as a proposition for the user in the order in which the derivation
  has them, and the theorem R1 ==> ... ==> Rr ==> the goal of the derivation: the conditions for
  the user, and nothing else.

  The theorem is made in one walk along the derivation, from the facts in hand at each place:
  the literals of the conditions, as formulas.  Under a wrapper, what the conditions have under a
  wrapper that says the same is in hand too.  A goal is proved by its first solution all of whose
  premises hold: the rule of the solution on their theorems.  The walk follows three rules.

  1. Taking a disjunction apart.  A disjunction among the literals is taken apart where it
     first holds: at the top, at the wrapper of its own opening, or under a branch of a
     disjunction that has it.  It is not taken apart where a branch of it holds already, for
     under that branch nothing would be new.  What follows is done under each of its branches,
     and the theorems are joined by disjE.  That stops at the first branch under which the walk
     fails, and at the first whose theorem does not have the branch among its hypotheses: that
     theorem holds whichever branch holds.  The disjunctions of the conditions at their own
     openings so give at most 2^(n - 1) walks of the derivation where the conditions show n
     solutions, which concept_fact_max_solution_number bounds.

  2. A disjunction read at another opening of a wrapper that says the same is not taken apart
     at the wrapper, where each would double the walk at every such wrapper: it is kept for the
     goals below.  Where a goal with alternatives has none of them proved, every disjunction so
     kept that adds something is taken apart as in rule 1, and that goal is walked again under
     their branches, with the goals below it.  No other goal takes a kept disjunction apart.
     Why this finds what the cleaning dropped.  The cleaning uses a kept disjunction only
     whole, to drop a disjunction that the derivation leaves below its opening and that it
     implies.  Only a goal with alternatives leaves a disjunction, so the dropped one was left
     by such a goal, and under each branch of the kept one, one alternative of that goal has
     what it needs.  A goal with one alternative never needs this itself, only the goals below
     it may: only a disjunction is dropped against a kept one, so every condition it looks up
     is in hand without taking one apart.  A redundant branch is not missed: each of the
     others is still what one alternative needs.

  3. What the walk finds of a goal is kept, by the number of the goal, and taken again where the
     facts in hand allow it.
     - A fact is assumed where it is read, and where the walk leaves that place, its theorem takes
       the place of the assumption.  So what is proved there does not rest on the hypotheses of
       the wrapper at which the fact is read, at the parameters of this one opening: with these it
       could not be taken again at another opening.
     - A goal is walked only with the facts that can serve it, and one that leaves nothing open
       with none.  A literal can if it speaks of no free variable but those of the conditions
       that the goal leaves open and of the hypotheses of the wrappers around these: any other
       gives none of these conditions, at whatever wrapper it is read.  A disjunction can if each
       of its branches has a literal that can: under a branch without one, the goal is proved
       from the other facts or not at all.
     - A theorem is taken again where the facts among its hypotheses are in hand, as
       propositions.  A goal that was not proved is not walked again where each fact in hand is,
       as it is written, one of those that were in hand then: fewer facts prove no more.  As it is
       written, because the walk finds a condition among literals, and one proposition can be two
       of them: !!x. x : I ==> r x as a rule states it, and r x under a wrapper !!x. x : I ==>.
     - A goal can have a theorem for each choice of the branches of several disjunctions.  All are
       kept, for the choices that differ only in branches that the theorem does not rest on, and
       stored by the facts that they rest on, so that no walk compares its facts with those of
       each.  Where a branch ends, the failures found under it are dropped: under another branch
       another fact is in hand.
     - The other hypotheses of a theorem hold wherever its number stands.  Goals have one key
       only under the same hypotheses in force, or, where one is solved without conditions,
       where those that its derivation uses are in force (key_term_of, served).  What rules,
       equations and closings assume themselves are assumptions of the context and premises in
       force where the search started.

  So the theorem has no hypothesis but the last ones, and a goal is walked again only under
  another choice of branches, or where a wrapper brings a fact in hand that can serve it and is
  not in hand at another place of the goal; one that is not proved also where another goal takes
  the same disjunction apart (rule 2).  Where a disjunction is read at another opening of a
  wrapper that says the same, that is under each choice of the branches that rule 2 takes, and
  at each opening where a branch speaks of a parameter: only the search distance bounds that*)
fun tidy ctxt ({derivation as {top, goals}, closed}: found) =
  let
    val as_shown = kernel_of derivation;
    val read = reading I;
    val formula = literal_formula and prop = literal_prop;
    fun closed_by lit = find_first (closes (prop lit)) closed;
    val (closed_lits, open_lits) =
      List.partition (is_some o closed_by)
        (Kernel.conditions read as_shown);
    (*without the redundant branches, made simpler again after each time that some are dropped*)
    fun needed lits =
      if Kernel.count lits = 1 then lits
      else
        let
          (*the premises in force have no schematic variable: each is assumed (Thm.assume)*)
          val around = #goal (the (Inttab.lookup goals top)) :: map prop closed_lits;
          val lits' = without_redundant (Proof_Context.theory_of ctxt) around lits;
        in
          if Kernel.count lits' = Kernel.count lits then lits
          else needed (Kernel.clean_conj read closed_lits lits')
        end;
    val conj = closed_lits @ needed open_lits;
    (*the same proposition once*)
    val conditions =
      distinct (op aconv) (map prop (filter_out (is_some o closed_by) conj));

    fun prove () =
      Concept_Type.fixing ctxt (map Thm.prop_of closed @ Intro.derivation_terms derivation)
        (fn ctxt' => fn freeze => fn fix =>
          let
            val cert = Thm.cterm_of ctxt' o fix;

            (*a fact, and its assumption*)
            fun fact lit = HOLogic.mk_Trueprop (formula lit);
            val assumed = Thm.assume o cert o fact;
            fun rests_on th prop = member (op aconv) (Thm.hyps_of th) prop;
            (*th with the theorem of a fact in the place of the assumption of the fact; that theorem
              is made only where th rests on the fact*)
            fun by_fact (lit, fact_th) th =
              let val prop = fix (fact lit) in
                if rests_on th prop then
                  Thm.implies_elim (Thm.implies_intr (cert prop) th) (Lazy.force fact_th)
                else th
              end;

            (*A from Trueprop (Intro.formula_of A)*)
            fun prop_of_formula A th =
              Thm.equal_elim (Thm.symmetric (Intro.formula_conv ctxt' (cert A))) th;

            (*what is in hand under a wrapper by a fact under a wrapper that says the same: the
              literal with the parameters of this one, and its theorem from that fact and from
              the hypotheses of this one*)
            fun opened w (held as Kernel.Under (w', lit)) =
                  (case #at_wrapper read (w, (w', lit)) of
                    SOME lit' =>
                      let
                        fun theorem () =
                          Drule.implies_elim_list
                            (prop_of_formula (under_formula w' lit) (assumed held)
                              |> at_params cert w)
                            (map (Thm.assume o cert) (#hyps w));
                      in [(lit', Lazy.lazy theorem)] end
                  | NONE => [])
              | opened _ _ = [];

            (*the same theorem under each branch of the disjunction th, if go_on gives one under
              each: then that theorem.  The first branch under which it gives none ends it, and
              so does one under which it gives a theorem without the branch among its
              hypotheses: that one holds whichever branch holds (rule 1)*)
            fun cases th branches go_on =
              (case branches of
                branch :: (rest as _ :: _) =>
                  let
                    val (P, Q) = (conjunction branch, formula (Kernel.Or rest));
                    val (cP, cQ) = apply2 (cert o HOLogic.mk_Trueprop) (P, Q);
                  in
                    go_on (branch, Thm.assume cP) |> Option.mapPartial (fn th1 =>
                      if not (rests_on th1 (Thm.term_of cP)) then SOME th1
                      else
                        cases (Thm.assume cQ) rest go_on |> Option.map (fn th2 =>
                          disj_elim th (Thm.implies_intr cP th1) (Thm.implies_intr cQ th2)))
                  end
              | _ => go_on (the_single branches, th));

            (*two literals that are the same as they are written, at the same openings: they
              read the same at every wrapper*)
            val same_written =
              Kernel.literal_eq true
               {wrapper = K NONE, trivial = #trivial read, same = #same read,
                at_wrapper = fn (w, (w', lit)) => if same_opening (w, w') then SOME lit else NONE};
            val in_hand = member same_written;

            (*a literal that adds nothing to the facts in hand: as it is written it is one, or it
              is a disjunction every literal of one of whose branches is, so that under that
              branch nothing would be new*)
            fun nothing_new known lit =
              in_hand known lit orelse
                (case lit of
                  Kernel.Or branches => exists (forall (in_hand known)) branches
                | _ => false);

            (*what the walk has found of a goal, by its number (rule 3): its theorems, by the facts
              that they rest on; and the facts that were in hand where it was not proved*)
            val proved = Unsynchronized.ref (Inttab.empty: thm by_set Inttab.table);
            val failed: (wrapper, cond) Kernel.literal list list Inttab.table Unsynchronized.ref =
              Unsynchronized.ref Inttab.empty;
            (*a number for the proposition of a fact*)
            val fact_numbers = Unsynchronized.ref (Termtab.empty: int Termtab.table);
            fun fact_number prop =
              (case Termtab.lookup (! fact_numbers) prop of
                SOME i => i
              | NONE =>
                  let val i = serial ()
                  in Unsynchronized.change fact_numbers (Termtab.update (prop, i)); i end);

            (*go_on with more facts in hand, given with their theorems, which take the places of
              the facts in what it gives; one that adds nothing is left out, and a disjunction is
              taken apart: where a branch ends, the failures found under it are dropped (rule 3)*)
            fun with_facts [] known go_on = go_on known
              | with_facts ((lit, th) :: more) known go_on =
                  if nothing_new known lit then with_facts more known go_on
                  else
                    (case lit of
                      Kernel.Or branches =>
                        cases (Lazy.force th) branches (fn (branch, th') =>
                          let
                            val earlier = ! failed;
                            val ths = Concept_Package.conjuncts (length branch) th';
                          in
                            with_facts ((branch ~~ map Lazy.value ths) @ more) known go_on
                            |> tap (fn _ => failed := earlier)
                          end)
                    | _ => with_facts more (lit :: known) go_on |> Option.map (by_fact (lit, th)));

            (*of each goal that leaves a condition open, by its number, the free variables of the
              conditions that it leaves open and of the hypotheses of the wrappers around these*)
            val variables =
              Inttab.build (#goals as_shown |> Inttab.fold (fn (n, {solutions, ...}) => fn table =>
                let
                  fun left (Kernel.Condition c) =
                        if holds c then NONE else SOME (Frees.build (Frees.add_frees (shown c)))
                    | left (Kernel.Subgoal ({hyps, ...}: wrapper, k)) =
                        Option.map (fold Frees.add_frees hyps) (Inttab.lookup table k);
                in
                  (case map_filter left (maps #premises solutions) of
                    [] => table
                  | sets =>
                      Inttab.update (n, Frees.build (fold (Frees.fold Frees.add) sets)) table)
                end));
            fun within vars t = forall (Frees.defined vars) (Term.add_frees t []);
            (*a fact can serve a goal with these variables (rule 3)*)
            fun serves vars (Kernel.Cond c) = within vars (shown c)
              | serves vars (Kernel.Or branches) = forall (exists (serves vars)) branches
              | serves vars (Kernel.Under ({params, hyps}, lit)) =
                  let val vars' = fold (Frees.add_set o #2) params vars
                  in forall (within vars') hyps andalso serves vars' lit end;

            (*the theorem of the goal of number n, if its solutions give one, from the facts in
              hand: known, and the disjunctions read at another opening of a wrapper above
              (kept, rule 2)*)
            fun goal known0 kept0 n =
              let
                val {solutions, ...} = the (Inttab.lookup goals n);
                val serving =
                  (case Inttab.lookup variables n of
                    SOME vars => filter (serves vars)
                  | NONE => K []);
                val (known, kept) = (serving known0, serving kept0);
                val facts = known @ kept;
                val props = map fact facts;
                val numbers_of = Ord_List.make int_ord o map fact_number;
                val theorems = the_default no_sets (Inttab.lookup (! proved) n);
                fun fails () =
                  Inttab.lookup_list (! failed) n
                  |> exists (fn facts' => subset same_written (facts, facts'));
                fun walk known kept = get_first (solution known kept) solutions;
              in
                (case value_within theorems (numbers_of props) of
                  NONE =>
                    if fails () then NONE
                    else
                      let
                        val _ = Option.app (ignore o Unsynchronized.inc) (Walked_Counter.get ctxt);
                        val result =
                          (case (walk known kept, solutions) of
                            (NONE, _ :: _ :: _) =>
                              (*every kept disjunction that adds something is taken apart here; the
                                others never will add anything below*)
                              (case filter_out (nothing_new known) kept of
                                [] => NONE
                              | taken =>
                                  with_facts
                                    (map (fn lit => (lit, Lazy.value (assumed lit))) taken) known
                                    (fn known' => walk known' []))
                          | (result, _) => result);
                        val _ =
                          (case result of
                            SOME th =>
                              Unsynchronized.change proved
                                (Inttab.map_default (n, no_sets)
                                  (update_set (numbers_of (filter (rests_on th o fix) props)) th))
                          | NONE => Unsynchronized.change failed (Inttab.cons_list (n, facts)));
                      in result end
                | proved_before => proved_before)
              end

            (*every step takes its theorem as the derivation has it, and none unifies: the rule on
              the theorems of its premises, the equation of a condition backwards, that of a
              hypothesis forwards*)
            and solution known kept (Intro.Solution {rule, premises, ...}) =
              let
                val rule' = freeze (Lazy.force rule);
                fun all [] = SOME []
                  | all ((p, prem) :: more) =
                      (case premise known kept p prem of
                        SOME th => Option.map (cons th) (all more)
                      | NONE => NONE);
              in
                all (premises ~~ Thm.prems_of rule') |> Option.map (Drule.implies_elim_list rule')
              end

            (*the theorem of a premise of a rule, as the rule has it (prem)*)
            and premise known _ (Intro.Remaining (c as {simp, closed, ...})) _ =
                  let
                    val shown = Intro.shown_condition c;
                    fun backwards th =
                      (case simp of
                        SOME eq => Thm.equal_elim (Thm.symmetric (freeze (Lazy.force eq))) th
                      | NONE => th);
                    fun is_condition (Kernel.Cond c') = #same read (c', of_intro c)
                      | is_condition _ = false;
                  in
                    (case closed of
                      SOME th => SOME (by_closing (fix shown) (freeze th))
                    | NONE =>
                        if is_true shown then SOME @{thm TrueI}
                        else
                          Option.map (prop_of_formula shown o assumed)
                            (find_first is_condition known))
                    |> Option.map backwards
                  end
              | premise known kept (Intro.Concept {params, hyps, goal = n}) prem =
                  let
                    val w = {params = params, hyps = map Intro.shown_hypothesis hyps};
                    (*a disjunction read at another opening of a wrapper that says the same is
                      kept for the goals below (rule 2)*)
                    fun later (Kernel.Under (w', _), (Kernel.Or _, _)) = not (same_opening (w, w'))
                      | later _ = false;
                    val (read_elsewhere, at_once) =
                      known |> maps (fn held => map (pair held) (opened w held))
                      |> List.partition later |> apply2 (map #2);
                    fun forwards {hyp = _: term, simp} th =
                      (case simp of
                        SOME eq => Thm.equal_elim (freeze (Lazy.force eq)) th
                      | NONE => th);
                    (*the parameters and the hypotheses in the places that the rule has for them*)
                    fun close (\<^Const_>\<open>Pure.all _ for \<open>Abs (_, _, A)\<close>\<close>) ((_, v) :: vs) hyps' th =
                          let val x = fix (Free v) in
                            Thm.forall_intr (cert x) (close (Term.subst_bound (x, A)) vs hyps' th)
                          end
                      | close (\<^Const_>\<open>Pure.imp for A B\<close>) vs hyps' th =
                          Thm.implies_intr (cert A) (close B vs (Thm.assume (cert A) :: hyps') th)
                      | close _ _ hyps' th =
                          Drule.implies_elim_list (fold_rev (Thm.implies_intr o cert) (#hyps w) th)
                            (map2 forwards hyps (rev hyps'));
                  in
                    with_facts at_once known (fn known' =>
                      goal known' (kept @ map #1 read_elsewhere) n)
                    |> Option.map (close prem params [] o fold by_fact read_elsewhere)
                  end;

            (*a literal holds by the theorem of its closing, else by assumption*)
            fun held lit =
              (case closed_by lit of
                SOME th => by_closing (fix (prop lit)) (freeze th)
              | NONE => Thm.assume (cert (prop lit)));
            val formula_rule = Conv.fconv_rule (Intro.formula_conv ctxt');
          in
            with_facts (map (fn lit => (lit, Lazy.lazy (fn () => formula_rule (held lit)))) conj) []
              (fn known => goal known [] top)
            |> the |> fold_rev (Thm.implies_intr o cert) conditions
          end);
  in {conditions = conditions, proof = Lazy.lazy prove} end;

fun prove ctxt found = Lazy.force (#proof (tidy ctxt found));



(** searches around a search **)

(*What a search tells the searches that are started while a goal or a condition of this one is
  simplified, by the selector Simpset or in a closing.  dist, steps: of the situation: a search
  inside goes on from them; under_way: the forms of the goals under way in the situation, each
  with its entry; way: of the goal or the step whose work starts the searches inside, of the top
  goal where a condition is read for the user*)
type level =
 {id: serial, dist: int, steps: int, under_way: (term * (int * int)) list,
  way: Intro.entry list};

(*where a search starts, below these levels: a search inside another one goes on from the
  distance and the steps of the situation that started it, one step further, with the way of
  that work; the outermost search starts from nothing*)
fun start_of (levels: level list) =
  (case levels of
    {dist, steps, way, ...} :: _ => {dist = dist, steps = steps + 1, way = way}
  | [] => {dist = 0, steps = 0, way = []});

(*the marks of the goals under way around, by levels, whose form has the proposition t: one
  for each level where one is.  A goal of such a form is put aside (tell), and a record whose
  book has such a form is not given (cached)*)
fun marks_at (levels: level list) t : mark list =
  levels |> maps (fn {id, under_way, ...} =>
    (case AList.lookup (op aconv) under_way t of
      SOME key => [(id, key)]
    | NONE => []));

(*The simpset of a call, made once by the outermost search, at simp depth 0: the closing simpset
  of the contextual simpset (Concept_Type.contextual_simpset: the simpset kept first around the
  context, else that of the context).  Its solvers are those of the simpset that the simp call
  came in with: a subgoaler changes them for its own work, and a closing is to be as the user's
  simplification of its subgoal (4.13 of the cache plan)*)
fun call_simpset ctxt =
  let
    val ss = Concept_Type.contextual_simpset ctxt;
    val solvers =
      Simplifier.solvers
        (Simplifier.put_simpset (the_default ss (Concept_Type.call_simpset ctxt)) ctxt);
  in
    Concept_Type.closing_simpset ctxt
      (Simplifier.simpset_of (Simplifier.put_solvers solvers (Simplifier.put_simpset ss ctxt)))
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

exception Search_Needed = Concept_Type.Search_Needed;
val with_search_counter = Concept_Type.with_search_counter;

(*the theorems of the outermost hypotheses in force of a search that starts in a context: the
  premises put by with_premises, then those that the simplifier has assumed there, each once:
  the simplifier of a closing assumes again, from the subgoal, what the simpset of the call has
  assumed already*)
fun local_prem_thms ctxt =
  distinct Thm.eq_thm_prop (Premises.get ctxt @ Simplifier.assumed_prems ctxt);

(*The context in which the solver of a call runs on a subgoal with in_force hypotheses in
  force: ctxt with the simpset of the call and with the counters of ctxt (how the
  steps of a run count, run_solver decides), telling every solver of the call what
  Solver_Context holds.  The hypotheses in force reach the solver in the
  subgoal, and a search started in its run reads those that the simplifier assumes from it; so
  the premises put by with_premises are dropped here.  The simpset of the call keeps the
  premises of its contextual simpset: those that the simplifier around the outermost search has
  assumed, not those that the solver concept_fact or Concept_Reasoner.give_premises puts into
  the context of that search.  The simplifier of a closing assumes them a second time from the
  subgoal, and local_prem_thms reads them once.  for_closing puts on the context of a premise
  state what this puts for a closing*)
fun solver_context_of simpset in_force ctxt =
  ctxt
  |> Concept_Type.put_closing_simpset simpset
  |> Premises.put []
  |> Solver_Context.put (SOME {in_force = in_force});

(*what a bounded run gave: its result, or the bound that it reached*)
datatype 'a outcome = Gave of 'a | Reached of bound;

(*A search ends without a solution free of conditions while goals of it cannot be told, or
  conditions of it are left open, because of goals under way around it: the marks of those.
  Each search around takes its own marks and passes the others on: where they kept a goal of it
  untold, the branch waits for one of them and the goal is told again later; where they ended
  an application of the solver of a closing of it, that application gives no more*)
exception GIVE_UP of mark list;

(*A solution of the solver on subgoals.  values: of the variables that were not fixed; closed:
  for each subgoal, a theorem of a proposition with the beta-eta normal form of the subgoal at
  the values; key: the watched terms at the values, the same for the solutions that give them
  the same instances up to eta and the names of the variables that the solutions bring*)
type solution = {values: typ TVars.table * term Vars.table, closed: thm list, key: term};

(*The solutions of a solver on subgoals together, in the context of a fixing of their schematic
  variables but those of free, as the simplifier solves the conditions of a rule
  (solve_all_tac): the subgoals of one state, each in HHF normal form, as the subgoals of a
  proof state are (a condition with parameters of its own stands under the hypotheses in force
  otherwise, and a tactic that focuses a subgoal fails on that), each whose conclusion is a
  conjunction taken apart into its conjuncts (conjI), so that, within the bounds of one closing,
  which its conjuncts share, a conjunction is closed exactly where its conjuncts, as conditions
  of their own, are, whatever the solver; the solver on the first of them, which it closes or
  else has failed, and so on, back to a further closing of an earlier one where a later one
  fails (distinct_closings).  The variables of free and the watched terms stand in the state as
  terms, so that it has their values.  A variable that a solution leaves or brings, the same in
  all that the solution gives, gets an index that no other solution has.  A search inside one
  application of the solver that gives up ends that application alone, and on_give_up gets its
  marks.  The sequence is to be pulled in ctxt*)
fun solutions solver on_give_up ctxt ({fix, thaw_thm, ...}: Concept_Type.fixing) subgoals
    ((freeT, free): variables) watched : solution Seq.seq =
  let
    val witnesses =
      map (Logic.mk_term o Logic.mk_type o TVar) freeT @ map (Logic.mk_term o Var) free @
      map Logic.mk_term watched;
    val parts = subgoals @ witnesses;
    val (n, k) = (length subgoals, length witnesses);
    val maxidx = fold (Integer.max o Term.maxidx_of_term) parts ~1;

    (*the states that one application of the solver gives; a search inside the application that
      gives up ends the application, and on_give_up gets its marks*)
    fun solver_tac i st =
      let
        fun guarded results =
          Seq.make (fn () =>
            (case Seq.pull results of
              SOME (st', results') => SOME (st', guarded results')
            | NONE => NONE)
            handle GIVE_UP marks => (on_give_up marks; NONE));
      in guarded (Seq.make (fn () => Seq.pull (Simplifier.solver ctxt solver i st))) end;

    fun solution st =
      let
        val th = Goal.conclude st;
        val th' =
          if Thm.maxidx_of th < 0 then th
          else Thm.incr_indexes (Intro.fresh_index maxidx) (Drule.zero_var_indexes th);
        val (closed, rest) = chop n (Conjunction.elim_balanced (n + k) th');
        val (valued, watched') = chop (length freeT + length free) rest;
        val key =
          Intro.canonical
            (Envir.eta_contract
              (Logic.mk_conjunction_list (map (Logic.dest_term o Thm.prop_of) watched')));
        val (types, terms) =
          chop (length freeT) (map (Logic.dest_term o Thm.prop_of o thaw_thm) valued);
        val instT = TVars.make (freeT ~~ map Logic.dest_type types);
        val inst =
          Vars.make (map2 (fn (xi, T) => fn u => ((xi, Term_Subst.instantiateT instT T), u))
            free terms);
      in {values = (instT, inst), closed = map thaw_thm closed, key = key} end;
  in
    Goal.init (Thm.cterm_of ctxt (fix (Logic.mk_conjunction_balanced parts)))
    |> (Goal.precise_conjunction_tac (n + k) 1 THEN
        REPEAT_DETERM_N k (resolve0_tac [Drule.termI] (n + 1)) THEN
        ALLGOALS (Goal.norm_hhf_tac ctxt) THEN
        ALLGOALS (TRY o REPEAT_ALL_NEW (match_tac ctxt @{thms conjI})) THEN
        DEPTH_SOLVE (distinct_closings solver_tac 1) THEN
        flexflex_tac ctxt)
    |> Seq.map solution
  end;

(*f within the bounds of one run of the solver of a closing: what it gave; or the bound that it
  reached.  With a bound, the simplifier steps of f count on a counter of their own alone,
  within that bound; without one it opens no counter, and they count on the counters open in
  ctxt, as the steps of the simplifier there do.  The goals that the searches inside it tell
  count on a counter of its own too, within goals, and on those around it: where one of those
  has reached its bound, STOP.  What f raises goes through.  for_closing puts on the context of a
  premise state what this puts for a closing*)
fun within_bounds ({bound, ...}: closing) goals f ctxt =
  let
    val within_steps =
      (case bound of
        SOME n => Simp_Steps.limited_alone n f
      | NONE => SOME o f);
  in
    (case Goal_Count.limited goals within_steps ctxt of
      NONE => Reached Goals
    | SOME NONE => Reached Steps
    | SOME (SOME result) => Gave result)
  end;

(*The run of the solver of a closing on a subgoal with in_force hypotheses in force, in the
  context of a solver made of ctxt, the schematic variables of the subgoal fixed, within the
  bounds of the closing (within_bounds): the theorem of the subgoal as it stands, so that its
  premises are the hypotheses in force literally, which the wrappers, the entrance or the
  simplifier around discharge, by the first solution; or none; or the bound that it reached*)
fun run_solver (closing as {solver, ...}: closing) goals simpset on_give_up ctxt
    (in_force, subgoal) =
  let
    val fixing as {context = ctxt', ...} =
      Concept_Type.fix_schematics (solver_context_of simpset in_force ctxt) [subgoal];
    val ct = Thm.cterm_of ctxt subgoal;
    fun first ctxt'' =
      Seq.pull (solutions solver on_give_up ctxt'' fixing [subgoal] ([], []) [])
      |> Option.map (fn ({closed, ...}, _) => Concept_Type.stating ct (the_single closed));
  in within_bounds closing goals first ctxt' end;

(*whether the counters open in a context, of one kind (Simp_Steps.room or Goal_Count.room), take
  n events more; and whether none of them, of either kind, has reached its bound*)
fun room_for room n ctxt = (case room ctxt of SOME m => m >= n | NONE => true);
fun has_room ctxt = room_for Simp_Steps.room 0 ctxt andalso room_for Goal_Count.room 0 ctxt;

(*The run of the solver of a closing for the values of the variables free: on subgoals, each
  with in_force hypotheses in force, together, every other schematic variable of them fixed,
  within the bounds of one closing.  The solutions taken, in the order of the solver: the first
  one; where terms are watched, every further one that gives them an instance that no earlier
  one gives.  Each solution that the solver gives counts as one goal told, in the run.  The
  run ends where a counter has reached its bound, read from the counters since a solver may
  swallow what a counter raises; the solutions taken before stay*)
fun run_for_values (closing as {solver, ...}: closing) goals simpset on_give_up ctxt
    {in_force, subgoals, free, watched} =
  let
    val fixing as {context = ctxt', ...} =
      Concept_Type.fix_schematics_except free (solver_context_of simpset in_force ctxt)
        (subgoals @ watched);
    val taken = Unsynchronized.ref ([]: solution list);
    fun take ctxt'' results =
      (case Seq.pull results of
        NONE => ()
      | SOME (solution: solution, results') =>
         (Goal_Count.step ctxt'';
          if has_room ctxt'' then
           (if exists (fn {key, ...}: solution => key aconv #key solution) (! taken) then ()
            else Unsynchronized.change taken (cons solution);
            if null watched then () else take ctxt'' results')
          else ()));
    val reached =
      (case
        within_bounds closing goals (fn ctxt'' =>
          take ctxt'' (solutions solver on_give_up ctxt'' fixing subgoals free watched)) ctxt'
       of
        Reached bound => SOME bound
      | Gave () => NONE);
  in {taken = rev (! taken), reached = reached} end;

(*What a search and the searches inside it have met, beside what it reads at its place, on
  which its result may depend (4.4 of the cache plan), in absolute numbers: deepest, the
  greatest distance and number of steps added up at which a depth was judged, of a step with
  goals or of a search at its entrance; innermost, the greatest number of searches around a
  search at its entrance; conditional, whether a step that leaves a condition was judged by
  max_leaps; counted, whether a way was written into counted; forms: of the goals told, as tell
  compares them with the goals under way around*)
type book =
 {deepest: int, innermost: int, conditional: bool, counted: bool, forms: unit Termtab.table};

val no_book: book =
  {deepest = ~1, innermost = ~1, conditional = false, counted = false, forms = Termtab.empty};

(*books of one thing met*)
fun depth_book d : book =
  {deepest = d, innermost = ~1, conditional = false, counted = false, forms = Termtab.empty};
fun nesting_book n : book =
  {deepest = ~1, innermost = n, conditional = false, counted = false, forms = Termtab.empty};
val condition_book: book =
  {deepest = ~1, innermost = ~1, conditional = true, counted = false, forms = Termtab.empty};
val counted_book: book =
  {deepest = ~1, innermost = ~1, conditional = false, counted = true, forms = Termtab.empty};
fun form_book t : book =
  {deepest = ~1, innermost = ~1, conditional = false, counted = false,
   forms = Termtab.make [(t, ())]};

(*b joined into the book b'.  b' is the larger one where a search notes what it meets, and
  Termtab.merge adds its second table into its first*)
fun join_books (b: book) (b': book) : book =
  {deepest = Int.max (#deepest b, #deepest b'), innermost = Int.max (#innermost b, #innermost b'),
   conditional = #conditional b orelse #conditional b', counted = #counted b orelse #counted b',
   forms = Termtab.merge (K true) (#forms b', #forms b)};

(*the one way to write into books: a book joined into each of them, the search's own and those
  of the searches around it (4.4 of the cache plan)*)
fun note books book = List.app (fn b => Unsynchronized.change b (join_books book)) books;

(*What the searches of one call from outside share.  levels: of the searches around, the
  innermost first; closing: of the call, with its simpset, made when first needed, and the
  premises of the simplifier around the outermost search, all those of its contextual simpset
  (call_prems), with their batches (call_batches, Intro.simp_premises); options: the values of
  the options that the searches of the call and their work read (option_values), among them
  the goals that the searches inside one run of the solver of the closing may tell, and whether
  the variables that a rule leaves get values; counted: the way of the goal told or the step
  with values that the call counted last; for a solution of a run for values, which counts
  after the goals that the searches inside the run tell, the way of the last of those goals,
  else of the run's step; books: of the searches around, the innermost first*)
type around =
 {levels: level list, closing: closing, simpset: Concept_Type.closing_simpset lazy,
  call_prems: term list, call_batches: (int * bool) list, options: option_values,
  counted: Intro.entry list Unsynchronized.ref, books: book Unsynchronized.ref list};

structure Around = Proof_Data
(
  type T = around option;
  fun init _ = NONE;
);

(*whether a search is around: a search that starts in this context is inside another one*)
val inside_search = is_some o Around.get;

(*the parameters of a search: no solution of the effective distance max_leaps; unconditional:
  no rule that leaves a condition; closing: how the conditions are closed, unless the search is
  inside another one, whose closing it follows*)
type search_args = {max_leaps: int, unconditional: bool, closing: closing};

(*what the searches of a call share, for a search that starts in ctxt with these parameters:
  those of the call around, or else those that the outermost search of a call sets*)
fun around_of ({closing, ...}: search_args) ctxt =
  (case Around.get ctxt of
    SOME around => around
  | NONE =>
      let
        val (call_prems, call_batches) =
          Intro.simp_premises
            (Simplifier.put_simpset (Concept_Type.contextual_simpset ctxt) ctxt);
      in
        {levels = [], closing = closing, simpset = Lazy.lazy (fn () => call_simpset ctxt),
         call_prems = call_prems, call_batches = call_batches, options = option_values ctxt,
         counted = Unsynchronized.ref [], books = []}
      end);

(* the key of the cache of the searches (WITH_CONCEPT_CACHE_PLAN.md) *)

(*What a search reads at its place beside its goal, which the search of a record must have read
  too (4.3 of the cache plan): its own parameters, and the values of the options of session
  Concept that it and its work read (option_values); the premises of the slot Premises, all those
  of the simplifier with their batches (Intro.simp_premises), and those among them that it has
  assumed, in the same order, each as a list; the closing of the call; the premises of the
  simplifier around the outermost search, with their batches (call_prems, call_batches); the
  simpset that the simp call came in with, by identity; whether forms are made there, whether
  its goal comes from simp (goal_from_simp), and the premises dealt with in the context, in their
  order*)
type cache_key =
 {leaps: int, unconditional: bool, options: option_values, premises: term list,
  simp_prems: term list, simp_batches: (int * bool) list, assumed: term list, closing: closing,
  call_prems: term list, call_batches: (int * bool) list, came_in: simpset option,
  making_form: bool, from_simp: bool, handled: Intro.handled list};

fun cache_key_of ({max_leaps, unconditional, ...}: search_args)
    ({closing, call_prems, call_batches, options, ...}: around) ctxt =
  let val (simp_prems, simp_batches) = Intro.simp_premises ctxt in
    {leaps = max_leaps, unconditional = unconditional, options = options,
     premises = map Thm.prop_of (Premises.get ctxt), simp_prems = simp_prems,
     simp_batches = simp_batches, assumed = map Thm.prop_of (Simplifier.assumed_prems ctxt),
     closing = closing, call_prems = call_prems, call_batches = call_batches,
     came_in = Concept_Type.call_simpset ctxt, making_form = Concept_Type.making_form ctxt,
     from_simp = Config.get ctxt goal_from_simp, handled = Intro.handled_premises ctxt}: cache_key
  end;

fun same_key (k: cache_key, k': cache_key) =
  let
    val props = eq_list (op aconv);
    fun same_handled (h: Intro.handled, h': Intro.handled) =
      #prop h aconv #prop h' andalso props (#hyps h, #hyps h') andalso #how h = #how h' andalso
      props (#prems h, #prems h') andalso #batches h = #batches h' andalso #fresh h = #fresh h';
  in
    #leaps k = #leaps k' andalso #unconditional k = #unconditional k' andalso
    #options k = #options k' andalso props (#premises k, #premises k') andalso
    props (#simp_prems k, #simp_prems k') andalso #simp_batches k = #simp_batches k' andalso
    props (#assumed k, #assumed k') andalso
    Simplifier.eq_solver (#solver (#closing k), #solver (#closing k')) andalso
    #bound (#closing k) = #bound (#closing k') andalso props (#call_prems k, #call_prems k') andalso
    #call_batches k = #call_batches k' andalso
    eq_option pointer_eq (#came_in k, #came_in k') andalso #making_form k = #making_form k' andalso
    #from_simp k = #from_simp k' andalso eq_list same_handled (#handled k, #handled k')
  end;

(*the terms of a key beside the goal: the names of the parameters of a search are fresh in
  their free variables and the goal's (4.14 of the cache plan).  Every pattern names all fields:
  one added later must be taken here*)
fun key_terms
    ({leaps = _, unconditional = _, options = _, premises, simp_prems, simp_batches = _, assumed,
      closing = _, call_prems, call_batches = _, came_in = _, making_form = _, from_simp = _,
      handled}: cache_key) =
  premises @ simp_prems @ assumed @ call_prems @
  maps (fn {prop, hyps, how = _, prems, batches = _, fresh = _}: Intro.handled =>
    prop :: hyps @ prems) handled;


(*where a run of the solver stands in a situation of a search: the distance, the steps and the
  entries under way of the situation.  What a search started inside the run reads*)
type at = int * int * (int * int) list;

(*What a run of the solver gave on a subgoal.  Closed: a theorem, by the solver of that name;
  it holds wherever the subgoal stands.  Open: none; bound, the bound of the closing that it
  reached.  Where no search started inside the run (at NONE), that holds wherever the subgoal
  stands in the search: only a search inside reads the situation.  Else it holds only where a
  new run would read what it read, at its at*)
datatype memo =
    Closed of thm * string
  | Open of {at: at option, bound: bound option};

(** the search **)

(*the key terms of goals, as key_term makes them, each with its key*)
structure Keys =
  Table(type key = (bool * (bool * bool)) * term
    val ord = prod_ord (prod_ord bool_ord (prod_ord bool_ord bool_ord)) Term_Ord.fast_term_ord);

(*the subgoals of conditions, each with the number of its hypotheses in force: the solver is
  told that number (Solver_Context), and H ==> c under no hypothesis is the same term as c
  under H*)
structure Subgoals = Table(type key = int * term val ord = prod_ord int_ord Term_Ord.fast_term_ord);


(** the ready-made solver simplifier, with the premise states of a search **)

(*What a premise state gives a closing on a subgoal L ==> c, decided where it is made, from the
  equation (L ==> PROP ?X) == R of L simplified as asm_full_simp_tac simplifies them
  (Simplifier.asm_full_simp_premises) and the context that comes with it: where R has no ?X,
  the equation alone, which takes the subgoal to R; where a context comes, R is L' ==> PROP ?X,
  and the equation goes with the context in which c is then rewritten; else nothing to use.  No
  context comes where a rule or procedure on an implication has left ?X elsewhere than as the
  conclusion of R, or where the premises of R are not those under which ?X was last
  rewritten.  Stopped: the record of a making that a bound stopped, with the bound and the room
  that the making had on it.  It is met, in place of a making, where the room on the bound is
  the room recorded, the room of the other kind at least what the making counted of it, and,
  where the making started a search, the situation the making's; elsewhere the making runs*)
datatype premise_rewriting =
  Equation of thm | With_Context of thm * Proof.context | Nothing_To_Use | Stopped of bound * int;

(*What the ready-made solver simplifier keeps, in one search, of the premises L of a subgoal
  L ==> c under its parameters, for each number of hypotheses in force and L, as the memo keeps
  closings: what it gives a closing; the simplifier steps and the goals that the making counted,
  where a bound stopped it the refused one included, and the way of what its goals counted
  last, without the way of the closing that made it, where they counted one; where the making
  started a search, where it stood, the only place in which a state that gives something holds.
  Of a state that gives nothing to use nothing is used, in any situation*)
type premise_state =
 {rewriting: premise_rewriting, steps: int, goals: int, way: Intro.entry list option,
  at: at option};

(*the premise states for this closing in this search (inside_closing)*)
structure Premise_States = Proof_Data
(
  type T = premise_state list Subgoals.table Unsynchronized.ref option;
  fun init _ = NONE;
);

(*for tests, where one is put: counters of the makings of premise states begun, a making that
  a bound stops included, of the states found, of those found or met that noted a search, and
  of the records of stopped makings met*)
structure Premise_States_Counter = Proof_Data
(
  type T =
    {made: int Unsynchronized.ref, found: int Unsynchronized.ref,
      noted: int Unsynchronized.ref, met: int Unsynchronized.ref} option;
  fun init _ = NONE;
);

fun count_premise_states_for_tests counters = Premise_States_Counter.put (SOME counters);

(*The context of a premise state made ready for a closing on a subgoal, from being the context
  of the closing: what the context of a closing carries for that closing alone put on it, as
  inside, solve, solver_context_of, the fixing and within_bounds put it there: the searches
  around, the notes of the searches started, the counters of steps and goals, what the solver
  is told, the premises of with_premises; and the subgoal declared, and the number of fixed
  type variables raised to the larger of the two.  A datum that one of those puts later must be
  put here too.
  Not put: the final solver and the subgoaler of the closing (with_final_solver); the state
  keeps those of the closing that made it.  That is harmless: the final solver takes no part in
  the rewriting, as the subgoaler drops it, and the unsafe solvers that act in its place read
  the facts in hand from the context they run in.  The meters of the making stay open in the
  state's context and count every later rewriting there; that is harmless too: they have no
  bound and are not read after the making.
  Its fixed variables and its counter of bound names stay its own: the state serves a closing
  where they fit it (fits_closing)*)
fun for_closing from subgoal ctxt =
  ctxt
  |> Around.put (Around.get from)
  |> Concept_Type.searches_noted_as from
  |> Simp_Steps.inherit from
  |> Goal_Count.inherit from
  |> Solver_Context.put (Solver_Context.get from)
  |> Premises.put (Premises.get from)
  |> Concept_Type.fixed_types_as from
  |> Variable.declare_term subgoal;

(*the name that the next bound variable of ctxt gets; ctxt itself is not changed.  Bound names
  keep the order of their numbers under string_ord (Name.bound, name.ML)*)
fun next_bound_name ctxt = #1 (Term.dest_Free (#1 (Variable.next_bound ("", dummyT) ctxt)));

(*Whether the context of a premise state fits the closing on a subgoal, from being the context
  of the closing: every free variable of the subgoal that from fixes is fixed there, with the
  same declared type, every type variable of the subgoal has the same sort there, and the
  counter of bound names there is not below that of from.  Then the variables that the fixing
  of the closing has made are fixed there, and no name made there is one of them
  (Concept_Type.fix_schematics_except).  A parameter has no declared type in either context:
  where it occurs in L, the key fixes its type; elsewhere only its name matters*)
fun fits_closing from subgoal ctxt =
  forall (fn (x, _) =>
      not (Variable.is_fixed from x) orelse
        Variable.is_fixed ctxt x andalso
          Variable.default_type ctxt x = Variable.default_type from x)
    (Term.add_frees subgoal []) andalso
  forall (fn (a, _) => Variable.def_sort ctxt (a, ~1) = Variable.def_sort from (a, ~1))
    (Term.add_tfrees subgoal []) andalso
  is_greater_equal (string_ord (next_bound_name ctxt, next_bound_name from));

(*ctxt with the book b in front of the books of the searches around (Around)*)
fun with_book b =
  Around.map (Option.map
    (fn {levels, closing, simpset, call_prems, call_batches, options, counted, books} =>
      {levels = levels, closing = closing, simpset = simpset, call_prems = call_prems,
       call_batches = call_batches, options = options, counted = counted, books = b :: books}));

(*The premise state of the search for the subgoal body, L ==> c, of a closing in context ctxt,
  its parameters fixed there; the search's table, the level of the situation, the way counted
  last by the call.  The first state of the table for the number of hypotheses in force and L
  that is usable is used, as a hit of the cache of searches is (cached): it holds in the
  situation, its goals and steps fit the room of the counters, and its context fits the closing
  (fits_closing); its goals and steps are charged, its way is written into counted, and it notes
  a search where its making started one.  A state that gives nothing to use is usable anywhere,
  and nothing of it is used (no charge, no search noted, no way written): the closing then costs
  what the call without premise states costs.  Where none is usable, a record of a stopped
  making that is met (premise_rewriting) stands for the making: it notes a search where that
  started one, its way is written, its goals and steps are charged, and the counter of its bound
  refuses, as the making would end.  Else one is made, which counts its steps and goals on the
  counters of the closing as it goes and so reaches a bound where the call without premise states
  reaches it, and is kept where the counters have not reached their bounds.  Where the exception
  of a counter that has reached its bound ends it, and no counter of the other kind has reached
  its bound, it is recorded.  Whether its goals counted a way, a book of its own tells, as the
  book of a search tells the cache*)
fun premise_state_of table ({dist, steps = level_steps, under_way, way = level_way, ...}: level)
    counted ctxt body =
  let
    val at = (dist, level_steps, map #2 under_way);
    val prems = Drule.strip_imp_prems body;
    val key =
      (hypotheses_in_force ctxt, Logic.list_implies (map Thm.term_of prems, Term.dummy_prop));
    fun holds ({at = at', ...}: premise_state) = (case at' of SOME a => a = at | NONE => true);
    fun usable ({rewriting = Nothing_To_Use, ...}: premise_state) = true
      | usable {rewriting = Stopped _, ...} = false
      | usable (state as {rewriting, steps, goals, ...}) =
          holds state andalso
          room_for Goal_Count.room goals ctxt andalso room_for Simp_Steps.room steps ctxt andalso
          (case rewriting of
            With_Context (_, ctxt') => fits_closing ctxt (Thm.term_of body) ctxt'
          | _ => true);
    fun room_on Steps = Simp_Steps.room
      | room_on Goals = Goal_Count.room;
    fun other Steps = Goals
      | other Goals = Steps;
    fun counted_on Steps ({steps, ...}: premise_state) = steps
      | counted_on Goals {goals, ...} = goals;
    fun charge Steps n = Simp_Steps.charge n ctxt
      | charge Goals n = Goal_Count.charge n ctxt;
    (*a record of a stopped making met here, with its bound*)
    fun met (state as {rewriting = Stopped (bound, room), ...}: premise_state) =
          if room_on bound ctxt = SOME room andalso holds state andalso
            room_for (room_on (other bound)) (counted_on (other bound) state) ctxt
          then SOME (state, bound) else NONE
      | met _ = NONE;
    fun count which =
      Premise_States_Counter.get ctxt |> Option.app (ignore o Unsynchronized.inc o which);
    fun use (state as {rewriting = Nothing_To_Use, ...}: premise_state) = (count #found; state)
      | use (state as {steps, goals, way, at = at', ...}) =
          (count #found;
           if is_some at' then (count #noted; Concept_Type.note_search ctxt) else ();
           Goal_Count.charge goals ctxt;
           Simp_Steps.charge steps ctxt;
           Option.app (fn w => counted := w @ level_way) way;
           state);
    (*the count of the bound exceeds its room: the counters take the room and one more, and
      refuse*)
    fun meet (state as {way, at = at', ...}: premise_state, bound) =
      (count #met;
       if is_some at' then (count #noted; Concept_Type.note_search ctxt) else ();
       Option.app (fn w => counted := w @ level_way) way;
       charge (other bound) (counted_on (other bound) state);
       charge bound (counted_on bound state);
       raise Fail "premise_state_of: a record met within the room");
    fun make () =
      let
        val _ = count #made;
        val rooms = (Simp_Steps.room ctxt, Goal_Count.room ctxt);
        fun room_before Steps = #1 rooms
          | room_before Goals = #2 rooms;
        val book = Unsynchronized.ref no_book;
        val (ctxt1, read_steps) = Simp_Steps.meter (with_book book ctxt);
        val (ctxt2, read_goals) = Goal_Count.meter ctxt1;
        val (result, started) =
          Concept_Type.searches_started
            (Exn.result (fn ctxt' => Simplifier.asm_full_simp_premises ctxt' prems)) ctxt2;
        fun state_of rewriting : premise_state =
          {rewriting = rewriting, steps = read_steps (), goals = read_goals (),
           way =
            if #counted (! book)
            then SOME (take (length (! counted) - length level_way) (! counted))
            else NONE,
           at = if started then SOME at else NONE};
        (*the bound whose counter's exception exn is*)
        fun bound_of Simp_Steps.EXCEEDED = SOME Steps
          | bound_of Goal_Count.EXCEEDED = SOME Goals
          | bound_of _ = NONE;
        (*where a counter of ctxt has reached the bound whose exception ended the making, and none
          of the other kind has reached its bound, the making is recorded*)
        fun record bound =
          if not (room_for (room_on bound) 0 ctxt) andalso room_for (room_on (other bound)) 0 ctxt
          then
            Unsynchronized.change table
              (Subgoals.cons_list (key, state_of (Stopped (bound, the (room_before bound)))))
          else ();
      in
        (case result of
          Exn.Res (equation, context) =>
            let
              val x = Thm.term_of (Drule.strip_imp_concl (Thm.lhs_of equation));
              val rewriting =
                if not (Logic.occs (x, Thm.term_of (Thm.rhs_of equation)))
                then Equation equation
                else
                  (case context of
                    SOME state_ctxt => With_Context (equation, state_ctxt)
                  | NONE => Nothing_To_Use);
              val state = state_of rewriting;
            in
              if has_room ctxt then Unsynchronized.change table (Subgoals.cons_list (key, state))
              else ();
              state
            end
        | Exn.Exn exn => (Option.app record (bound_of exn); Exn.reraise exn))
      end;
    val states = Subgoals.lookup_list (! table) key;
  in
    (case find_first usable states of
      SOME state => use state
    | NONE =>
        (case get_first met states of
          SOME record => meet record
        | NONE => make ()))
  end;

(*(A ==> B) == (A ==> B') from B == B', without the hypothesis A (disch, raw_simplifier.ML)*)
fun disch A eq =
  Thm.implies_elim
    (Thm.instantiate
      (TVars.empty,
        Vars.make3 ((("A", 0), propT), A) ((("B", 0), propT), Thm.lhs_of eq)
          ((("C", 0), propT), Thm.rhs_of eq))
      Drule.imp_cong)
    (Thm.implies_intr A eq);

(*The subgoal body L ==> c of a closing in context ctxt rewritten by what a premise state gives
  (premise_rewriting): by the equation alone, to R; or to L' ==> c', c rewritten to c' by the
  simplifier in the state's context made ready for the closing (for_closing), with the prover of
  asm_full_simp_tac.  None where the state gives nothing to use.  ?X is the conclusion of the
  equation's left side (Raw_Simplifier.rewrite_premises)*)
fun body_eq_by_state ctxt rewriting body =
  let
    val c = Drule.strip_imp_concl body;
    fun at_c eq =
      let val x = Term.dest_Var (Thm.term_of (Drule.strip_imp_concl (Thm.lhs_of eq)))
      in Thm.instantiate (TVars.empty, Vars.make1 (x, c)) eq end;
  in
    (case rewriting of
      Equation eq => SOME (at_c eq)
    | With_Context (eq, state_ctxt) =>
        let
          val eq_c = at_c eq;
          val ctxt' = for_closing ctxt (Thm.term_of body) state_ctxt;
          val rewritten =
            Raw_Simplifier.rewrite_cterm (true, true, true)
              (Simplifier.simp_tac_prover ctxt') ctxt' c;
          val prems' = Drule.strip_imp_prems (Thm.rhs_of eq_c);
        in SOME (Thm.transitive eq_c (fold_rev disch prems' rewritten)) end
    | _ => NONE)
  end;

(*Subgoal i of st, of a closing in context ctxt, rewritten under its parameters, fixed as the
  simplifier fixes them, by the premise state of the search (premise_state_of,
  body_eq_by_state).  The rewriting differs from that of asm_full_simp_tac in two ways: the
  rules and procedures on an implication see L' ==> PROP ?X while the premises are rewritten,
  and those on the binders of the subgoal's parameters are not tried (HOL's subst_all,
  defined_all, triv_forall_equality).  None where the state gives nothing to use: then the call
  without premise states runs, and the closing that made the state pays its steps and goals
  twice*)
fun subgoal_by_state table level counted ctxt i st =
  let
    exception No_State;
    fun body_conv ctxt' body =
      (case
        body_eq_by_state ctxt' (#rewriting (premise_state_of table level counted ctxt' body)) body
       of
        SOME eq => eq
      | NONE => raise No_State);
  in SOME (Conv.gconv_rule (Conv.params_conv ~1 body_conv ctxt) i st) handle No_State => NONE end;

(*what asm_full_simp_tac does on subgoal i after its rewriting (generic_simp_tac): the unsafe
  solvers of the context, the last one first; else the looper, and asm_full_simp_tac on each
  subgoal that it makes*)
fun simp_end_tac ctxt0 i =
  let val ctxt = Concept.simp_entry ctxt0 in
    Concept_Type.simp_solvers_tac ctxt i ORELSE
    TRY ((Simplifier.loop_tac ctxt THEN_ALL_NEW Simplifier.asm_full_simp_tac ctxt) i)
  end;

(*The end of a closing on subgoal i rewritten by a premise state: where its conclusion is True,
  TrueI closes it; where it is another Trueprop and a premise is False, FalseE on that premise;
  else as asm_full_simp_tac ends (simp_end_tac).  Without premise states HOL's rules and
  procedures on an implication (implies_True_equals, False_implies_equals,
  eliminate_false_implies) collapse the first two to True, on which the solvers instantiate
  nothing; here they are closed so whatever the simpset of the closing, also one without
  them*)
fun premise_state_end_tac ctxt =
  SUBGOAL (fn (goal, i) =>
    let val concl = Logic.strip_assums_concl goal in
      if concl aconv \<^prop>\<open>True\<close> then resolve_tac ctxt @{thms TrueI} i
      else if HOLogic.is_Trueprop concl andalso
        member (op aconv) (Logic.strip_assums_hyp goal) \<^prop>\<open>False\<close>
      then (resolve_tac ctxt @{thms FalseE} THEN' eq_assume_tac) i
      else simp_end_tac ctxt i
    end);

(*The ready-made solver of a call, the results of one sequence: the solver that looks up facts,
  on the subgoal as it stands; then the simplifier on the subgoal, in the simpset of the context
  of the solver (call_simpset), HOL's unsafe solver holding the facts in hand
  (with_facts_in_hand).  In that simplification alone, the simplifier tries at its end the
  solver that looks up facts, on what it leaves of the subgoal, and after its states those of
  the other unsafe solvers (with_final_solver); the looper follows where none gives a state.  It
  does not try it on the subgoal as it stood: where the simplification changes nothing,
  Conv.gconv_rule keeps the state, and the solver that looks up facts would give again the
  states that it has given; there the other solvers act at once, and the looper where none of
  them gives a state.  On the conditions of the rules that the simplifier tries it takes no
  part: the simplifier rewrites as it rewrites without it.  It is made where the simplification
  starts; the simpset of the call, in which a solver of the user's runs, has no such solver.
  The simplifier on the subgoal: in a situation of a search, on a subgoal with premises, the
  rewriting by the premise state of the search (subgoal_by_state, which says how it differs from
  that of asm_full_simp_tac) and its end (premise_state_end_tac); else, and where that rewriting
  gives none, asm_full_simp_tac*)
val simplifier_solver =
  Simplifier.mk_solver "the simplifier" (fn ctxt =>
    Simplifier.solver ctxt lookup_solver APPEND'
      SUBGOAL (fn (written, i) =>
        let
          val at_end =
            Simplifier.mk_solver "concept_fact lookup" (fn ctxt' =>
              SUBGOAL (fn (goal, j) =>
                if goal aconv written then no_tac
                else Simplifier.solver ctxt' lookup_solver j));
          val ctxt' = with_final_solver at_end ctxt;
          fun simp_tac st = Simplifier.asm_full_simp_tac ctxt' i st;
        in
          (case (Premise_States.get ctxt, Around.get ctxt) of
            (SOME table, SOME {levels = level :: _, counted, ...}) =>
              if null (Logic.strip_assums_hyp written) then simp_tac
              else
                (fn st =>
                  (case subgoal_by_state table level counted ctxt' i st of
                    SOME st' => premise_state_end_tac ctxt' i st'
                  | NONE => simp_tac st))
          | _ => simp_tac)
        end));

(*the ready-made closing simplifier, with a bound on its steps or without*)
fun simplifier bound : closing = {solver = simplifier_solver, bound = bound};

(*The key term of a goal: whether it must be solved without conditions; whether it is tried
  through its form only; whether it is tried through value arguments; its own proposition under
  the hypotheses in force at it.  The steps of a goal depend on nothing else of it, so the
  kernel may make them once for a key; only a form whose equation a search decides can differ
  between two goals of one key term, and then the goal told first gives the steps (4.7 of the
  search plan).  Goals of one key term have literally the same hypotheses in force; goals of
  different key terms have one key only where served gives it: so a goal that must be solved
  without conditions and one that need not be share a solution only where it leaves none.  The
  kernel asks that, in the steps of one goal, premises of one key leave what says the same:
  they have one key term, so one proposition and the same hypotheses in force, and their own
  wrappers then differ only by copies of hypotheses in force and by parameters that the
  proposition does not have; or served gave them the key of a goal solved without conditions,
  which leaves nothing*)
fun key_term_of unconditional through_values ({from_form, ...}: source) hyps prop =
  let val form_only = (case from_form of SOME {only, ...} => only | NONE => false)
  in ((unconditional, (form_only, through_values)), Logic.list_implies (hyps, prop)) end;

fun key_term (goal as {prop, unconditional, through_values, ...}: goal) =
  let val {source, around} = told_of goal
  in key_term_of unconditional through_values source (#hyps around) prop end;

(*the hypotheses among hyps on which the closings in a derivation rest: the premises of the
  theorem of a closed condition are the hypotheses in force around it*)
fun uses hyps (derivation: (goal, rule, cond) Kernel.derivation) =
  conds derivation
  |> maps (fn {closed = SOME _, around, ...} => #hyps around | _ => [])
  |> filter (member (op aconv) hyps)
  |> distinct (op aconv);

(*The rules of the returned derivation, in premise order within each alternative: those of each
  number once, at the first premise that has it.  Steps through a form or value arguments have no
  entry.  Each rule reports its own conditions.*)
fun trace_applied ctxt derivation thaw =
  let
    fun line params goal premises ({rule, pos, ...}: Intro.entry) =
      let
        val prop = Thm.prop_of rule;
        val conditions = map_filter remaining premises;
        (*Substitute before thawing changes the types of the parameters.*)
        val rename = binder_names params (prop :: goal :: conditions);
        val show = quote o Syntax.string_of_term ctxt o thaw o rename;
        val left =
          (case conditions of
            [] => "no conditions"
          | [c] => "one condition: " ^ show c
          | cs => string_of_int (length cs) ^ " conditions: " ^ commas (map show cs));
      in
        tracing ("concept_fact: applied the rule " ^ show prop ^ Position.here pos ^
          " to " ^ show goal ^ "; this step leaves " ^ left)
      end
    and remaining (Intro.Remaining c) =
          if holds (of_intro c) then NONE else SOME (Intro.shown_condition c)
      | remaining (Intro.Concept _) = NONE;
    fun solution params goal (Intro.Solution {entry, premises, ...}) () =
      Option.app (line params goal premises) entry;
  in fold_solutions solution derivation () end;

(*Where a search traces (trace) and finds no plan: the nearest branch that the limit of distance
  cut, where one was, else that the goal has no solution; then each premise that a rule on an
  entry that the kernel reached proposed and that stayed unproved, in the kernel's order, each
  line once (section 6 of the trace design).  The kernel hands out none where the search does
  not trace.  The step from the form of a goal to the goal as written is no rule: it gives no
  line, and the entry of the form comes after it.  The search does not say these lines: it
  hands them out (searched), for a caller that goes on after it to say where its call as a
  whole has failed (search_with_way).  shown: a term as the lines show it, such as the goal with
  the schematic variables that the caller had fixed; the parameters of wrappers in force at a
  goal are shown by the names of their binders*)
fun trace_unproved trace ctxt prop leaps cut (unproved: (goal, rule) Kernel.unproved list) shown =
  let
    fun show_at ({outer, wrapper, ...}: goal) =
      quote o Syntax.string_of_term ctxt o with_binder_names (#params outer @ #params wrapper) o
        shown;
    fun line (G: goal) {rule = Rule {entry, ...}, premise = P: goal} =
          SOME ("concept_fact: a rule" ^ Position.here (#pos entry) ^ " for " ^
            show_at G (#prop G) ^ " needs " ^ show_at P (Intro.under (#wrapper P) (#prop P)) ^
            ", which was not proved automatically")
      | line _ {rule = Theorem _, ...} = NONE;
  in
    trace_goal_as shown trace ctxt [] prop (fn _ =>
      (case cut of
        SOME d =>
          " has no solution up to distance " ^ string_of_int (leaps - 1) ^
          ". The nearest branch cut by this limit is at distance " ^ string_of_int d ^
          " (please try \"concept_fact distance: " ^ string_of_int d ^ "\")"
      | NONE => " has no solution"));
    unproved
    |> maps (fn {goal, needs} => map_filter (line goal) needs)
    |> distinct (op =)
    |> List.app tracing
  end;

(*for tests, where one is put: a counter of the searches that the cache does not give, one of
  the goals of the calls, and one of the runs of the closing on the subgoals of conditions, by
  whether they closed it*)
structure Made_Counter = Proof_Data
(
  type T = int Unsynchronized.ref option;
  fun init _ = NONE;
);

fun count_made_for_tests counter = Made_Counter.put (SOME counter);

structure Goals_Counter = Proof_Data
(
  type T = int Unsynchronized.ref option;
  fun init _ = NONE;
);

fun count_goals_for_tests counter = Goals_Counter.put (SOME counter);

structure Closings_Counter = Proof_Data
(
  type T = {held: int Unsynchronized.ref, opened: int Unsynchronized.ref} option;
  fun init _ = NONE;
);

fun count_closings_for_tests counters = Closings_Counter.put (SOME counters);

(*The search for a concept fact in a context that has the counters of goals of its call, with
  what the searches of the call share (call), and a book of its own, first among the books.
  Every goal told counts on the counters of goals open in the context.  Whether a
  search is stopped is read from them: once one of them has reached its bound, the outermost
  search gives what it has, and a search inside another one gives nothing and raises STOP.  A
  search inside another one finds nothing where the goal whose closing starts it has reached
  concept_fact_max_search_distance, as the kernel makes no step with goals from such a goal
  (5.7): its depth is judged at the entrance.  Nor does it find anything where more searches
  than concept_fact_max_nesting_depth stand around it; with concept_fact_trace the outermost
  search says so once, whatever its result (trace_nesting).  With the result: the keys that the
  search has made, the goals that it and the searches inside it have told, and, where a counter
  of goals has stopped it, the way of what the call counted last, where the counter stopped
  it; and the trace of the result (trace_applied or trace_unproved), silent where the search
  was stopped or does not trace; and its book*)
fun searched (args as {max_leaps = leaps, unconditional, ...}: search_args) (call: around) ctxt0
    prop =
    let
      val id = serial ();
      val around = Around.get ctxt0;
      val {levels, closing, simpset, call_prems, call_batches, options, counted,
        books = books_around} = call;
      (*what this search meets goes into its book and into those of the searches around*)
      val book = Unsynchronized.ref no_book;
      val books = book :: books_around;
      val note = note books;
      fun count way = (counted := way; note counted_book);
      (*a search inside another one goes on from the goal that started it, one step further;
        the way of the top goal is that of the work that started this search*)
      val {dist = start_dist, steps = start_steps, way = start_way} = start_of levels;
      val goals_before = the_default 0 (Goal_Count.count ctxt0);
      val prem_thms = local_prem_thms ctxt0;
      val local_prems = map Thm.prop_of prem_thms;
      (*whether the solver concept_fact has started this search on a goal from simp, read once
        here: the context of the search does not pass it on*)
      val from_simp = Config.get ctxt0 goal_from_simp;
      (*The context of this search, also for the theorems that are made of it later: without
        what the searches around tell, which holds only while they stand where they stood, nor
        their premise states.  The premises put by with_premises stay: they are in force for the
        searches that the selector Simpset starts in a situation of this one (solver_context_of
        drops them)*)
      val ctxt =
        Around.put NONE ctxt0 |> Premise_States.put NONE |> Config.put goal_from_simp false;
      val thy = Proof_Context.theory_of ctxt;
      (*whether this is the outermost search of a call that traces; the option is read once, here*)
      val outermost_trace = is_none around andalso Config.get ctxt0 Concept_Type.trace;
      (*whether this search traces: only the outermost search with conditions, the one of a
        concept_fact method, attribute or instance proof, not one of simp or of a closing*)
      val trace = outermost_trace andalso not unconditional;
      (*whether a counter of goals open here has reached its bound: that of the call, or that
        of a closing around this search*)
      fun out_of_goals () = not (room_for Goal_Count.room 0 ctxt);
      (*A simproc may have caught STOP.  Check before using the result of rewriting.*)
      fun check_goal_limit () = if out_of_goals () then raise Kernel.STOP else ();
      (*a search inside another one gives nothing from then on, whatever became of the STOP
        that the counter raised*)
      fun unless_stopped x =
        if is_some around then (check_goal_limit (); x) else x;

      (*A premise context made without a step bound of its own retains the search's open
        counters.  Reusing it under limited_alone would count on those counters too.*)
      fun new_states () = Unsynchronized.ref (Subgoals.empty: premise_state list Subgoals.table);
      val premise_states = new_states ();
      val bounded_states = if is_some (#bound closing) then premise_states else new_states ();
      (*the context for what the selector Simpset and a closing do in a situation of this
        search, for the goal or the step of this way.  for_closing puts on the context of a
        premise state what this puts for a closing*)
      fun inside way ({dist, steps, under_way, ...}: goal Kernel.situation) =
        let
          val level: level =
            {id = id, dist = dist, steps = steps,
             under_way = map (fn (goal, key) => (form_prop_of goal, key)) under_way,
             way = way};
        in
          ctxt
          |> Around.put
            (SOME
              {levels = level :: levels, closing = closing, simpset = simpset,
               call_prems = call_prems, call_batches = call_batches, options = options,
               counted = counted, books = books})
        end;
      fun inside_closing ({bound, ...}: closing) way situation =
        inside way situation
        |> Premise_States.put (SOME (if is_some bound then bounded_states else premise_states));

      (*the marks of this search, and those of the searches around*)
      fun split_marks marks = List.partition (fn (id', _) => id' = id) marks;
      (*The goals that a give-up or a goal under way around this search has kept untold, and
        the marks of searches around that give-ups have passed to closings of this search: each
        with what says whether it counts, which the kernel gives in the situation where it
        arose.  The marks of a goal stay registered while the goal is untold; a goal among them
        may have been told since.  Only a mark is registered: a give-up that names no search
        around registers nothing*)
      val untold = Unsynchronized.ref ([]: (goal * (unit -> bool)) list);
      val closing_marks = Unsynchronized.ref ([]: (mark list * (unit -> bool)) list);
      fun set_marks (situation: goal Kernel.situation) (goal as {told, ...}: goal) marks =
        (told := Untold marks;
         if null marks then ()
         else
           Unsynchronized.change untold
             (cons (goal,
               #register situation (fn () =>
                 (case ! told of Untold _ => true | Told _ => false)))));
      (*the marks that count: of the goals that are still untold, and those passed to closings*)
      fun outer_marks () =
        (maps (fn (marks, counts) => if counts () then marks else []) (! closing_marks) @
          maps (fn ({told, ...}: goal, counts) =>
              (case ! told of Untold marks => if counts () then marks else [] | Told _ => []))
            (! untold))
        |> distinct (op =);

      (*A search inside an application of the solver of the call gave up: that application
        gives no more.  The marks of this search in that give-up are dropped: they can only
        name the goal whose steps are made or the top goal, and a condition that needs either
        is circular on every branch.  Its marks of searches around are kept*)
      fun gave_up (situation: goal Kernel.situation) marks =
        (case #2 (split_marks marks) of
          [] => ()
        | outer =>
            Unsynchronized.change closing_marks (cons (outer, #register situation (K true))));
      (*the run of the solver of the call on a subgoal with in_force hypotheses in force, in a
        situation of this search: what it gave, and whether a search started inside it.
        for_closing puts on the context of a premise state the notes that this puts*)
      fun solve closing' situation way in_force subgoal =
        Concept_Type.searches_started
          (fn ctxt' =>
            run_solver closing' (#condition_solver_goal_limit options) (Lazy.force simpset)
              (gave_up situation) ctxt' (in_force, subgoal))
          (inside_closing closing' way situation);
      (*The values of a set of variables that a rule leaves, in a situation of this search
        under the hypotheses in force around: the subgoals of the run are its conditions, each
        under those hypotheses, at the parameters as the step has them; no run is kept.  A
        condition at the values is closed by its theorem of the run, as a closing closes one*)
      fun values_by closing' situation way (around as {hyps, ...}: wrapper)
          ({conditions, free, watched}: set) =
        let
          val under_hyps = curry Logic.list_implies hyps;
          fun closed_by th c : cond =
            {cond = c, simp = NONE,
             closed = SOME (Concept_Type.stating (Thm.cterm_of ctxt (under_hyps c)) th),
             how =
               SOME ([Intro.under around c], Solved (Simplifier.solver_name (#solver closing'))),
             around = around};
          val _ = count way;
          val {taken, reached} =
            run_for_values closing' (#condition_solver_goal_limit options) (Lazy.force simpset)
              (gave_up situation) (inside_closing closing' way situation)
              {in_force = length hyps, subgoals = map under_hyps conditions, free = free,
               watched = watched};
          (*a condition of the set that stays open, and of which no run of its own says more*)
          fun stopped bound (c as {cond, simp, how, ...}: cond) : cond =
            if holds c orelse is_some how then c
            else
              {cond = cond, simp = simp, closed = NONE,
               how = SOME (map (Intro.under around) conditions, Bound bound), around = around};
        in
          {solutions =
            taken |> map (fn {values, closed, ...}: solution =>
              {values = values, closed = map2 closed_by closed}: valued),
           stopped = (case reached of SOME bound => stopped bound | NONE => I)}: set_values
        end;
      val values = values_by closing;
      (*of a subgoal with the number of its hypotheses in force, by this search: what its
        latest run gave.  Subgoals that differ in the names of bound variables are one*)
      val simplified = Unsynchronized.ref (Subgoals.empty: memo Subgoals.table);
      fun at_of ({dist, steps, under_way, ...}: goal Kernel.situation) : at =
        (dist, steps, map #2 under_way);
      (*What make gives of a value argument u, u == u', in a situation of this search, as tell
        makes the form of a goal, within the same bound; none where a search inside gives up.
        Kept for this search in table by u with its schematic variables named canonically, and
        taken back to the names of u; where a search started inside, only for the same
        situation (CONCEPT_SKELETON_MATCHING_PLAN.md 2.6, 2.7)*)
      fun kept_value table make situation way u =
        let
          val c = Intro.canonical u;
          fun at_u eq =
            if c aconv u then eq
            else
              Thm.instantiate
                (Concept_Type.certify ctxt (Concept_Type.instantiation
                  (Pattern.match thy (c, u) (Vartab.empty, Vartab.empty))))
                eq
              |> Conv.fconv_rule Drule.beta_eta_conversion;
          fun kept (eq, NONE) = SOME eq
            | kept (eq, SOME at) = if at = at_of situation then SOME eq else NONE;
        in
          Option.map at_u
            (case Option.mapPartial kept (Termtab.lookup (! table) c) of
              SOME eq => eq
            | NONE =>
                let
                  val (eq, started) =
                    Concept_Type.searches_started (fn ctxt' => make ctxt' c)
                      (inside way situation);
                  val at = if started then (check_goal_limit (); SOME (at_of situation)) else NONE;
                in Unsynchronized.change table (Termtab.update (c, (eq, at))); eq end
                handle GIVE_UP marks => (gave_up situation marks; NONE))
        end;
      (*the form of a value argument of a rule, none where the two are the same*)
      val value_forms = Unsynchronized.ref (Termtab.empty: (thm option * at option) Termtab.table);
      val in_form = kept_value value_forms Intro.form_of_value_arg;
      (*the simplified writing of a value argument of a goal, as one of an entry is simplified
        for its shape (Intro.simplify_value), none where nothing changes or the simplifier fails*)
      val goal_values = Unsynchronized.ref (Termtab.empty: (thm option * at option) Termtab.table);
      val simplified_writing =
        kept_value goal_values (fn ctxt' => fn v =>
          (case Exn.result (Intro.simplify_value ctxt') v of
            Exn.Res eq => eq
          | Exn.Exn (exn as GIVE_UP _) => Exn.reraise exn
          | Exn.Exn (exn as Kernel.STOP) => Exn.reraise exn
          | Exn.Exn _ => NONE));
      (*the memo of a subgoal with the number of its hypotheses in force, where it holds in a
        situation of this search (memo), in a table of memos*)
      fun memo_in table situation key =
        (case Subgoals.lookup (! table) key of
          SOME (memo as Closed _) => SOME memo
        | SOME (memo as Open {at = NONE, ...}) => SOME memo
        | SOME (memo as Open {at = SOME at, ...}) =>
            if at = at_of situation then SOME memo else NONE
        | NONE => NONE);
      val memo_at = memo_in simplified;
      (*A subgoal with the number of its hypotheses in force, closed in a situation of this
        search: its theorem, and how; else how, where its run reached a bound.  Its memo is taken
        where it holds; else the solver runs again*)
      fun memo_result (Closed (th, name)) = (SOME th, SOME (Solved name))
        | memo_result (Open {bound, ...}) = (NONE, Option.map Bound bound);
      fun close_subgoal_by (closing', table) situation way (key as (in_force, subgoal)) =
        let
          fun run () =
            let
              val (gave, started) = solve closing' situation way in_force subgoal;
              fun open_with bound =
                Open {at = if started then SOME (at_of situation) else NONE, bound = bound};
              val memo =
                (case gave of
                  Gave (SOME th) => Closed (th, Simplifier.solver_name (#solver closing'))
                | Gave NONE => open_with NONE
                | Reached bound => open_with (SOME bound));
            in
              Unsynchronized.change table (Subgoals.update (key, memo));
              Closings_Counter.get ctxt0 |> Option.app (fn {held, opened} =>
                (case memo of
                  Closed _ => Unsynchronized.inc held
                | Open _ => Unsynchronized.inc opened) |> ignore);
              memo_result memo
            end;
        in
          (case memo_in table situation key of SOME memo => memo_result memo | NONE => run ())
        end;
      val close_subgoal = close_subgoal_by (closing, simplified);
      (*the same where it is known in the situation without running: else Unknown_Closing*)
      fun known_subgoal situation _ key =
        (case memo_at situation key of
          SOME memo => memo_result memo
        | NONE => raise Unknown_Closing);
      (*the subgoal of c, in beta-eta normal form, under the hypotheses in force around it:
        H1 ==> ... ==> Hn ==> c at the parameters of around; closed by close_subgoal or another
        closer of subgoals*)
      fun close_prop_with subgoal_closer situation way (around: wrapper) c =
        let
          val subgoal = Intro.under around c;
          val (th, how) = subgoal_closer situation way (length (#hyps around), subgoal);
        in
          (Option.map (at_params (Thm.cterm_of ctxt) around) th,
            Option.map (pair [subgoal]) how)
        end;
      (*A condition as a rule leaves it, with the equation to what selector_equation makes of
        it, where that differs: closed in a situation of this search under the hypotheses in
        force around it, where that can be done.  What the closing takes is the condition as
        selector_equation leaves it; True needs no closing.  Where that stays open and the
        rule writes the condition otherwise, the closing takes it as the rule writes it too: a
        premise in force is as its author wrote it, and one that states the condition in the
        rule's words closes it.  The condition is then kept as written, closed.  Else what
        became of it: the first attempt's where it reached a bound, else the second's*)
      fun closed_with subgoal_closer situation way around cond selected : cond =
        let
          val close_prop = close_prop_with subgoal_closer;
          val target = (case selected of SOME eq => Thm.term_of (Thm.rhs_of eq) | NONE => cond);
          val (th, how) =
            if is_true target then (NONE, NONE) else close_prop situation way around target;
          fun as_shown how : cond =
            {cond = cond, simp = Option.map Lazy.value selected, closed = th, how = how,
             around = around};
        in
          if is_some th orelse is_true target orelse is_none selected then as_shown how
          else
            (case close_prop situation way around cond of
              (th' as SOME _, how') =>
                {cond = cond, simp = NONE, closed = th', how = how', around = around}
            | (NONE, how') => as_shown (merge_options (how, how')))
        end;
      val closed = closed_with close_subgoal;

      (*The argument equations of a step, in a situation of this search under the hypotheses in
        force around (CONCEPT_SKELETON_MATCHING_PLAN.md 2.2, 2.6): closed by the solver of the
        call within a bound on steps of their own, that of the closing or else
        concept_fact_condition_solver_step_limit, counted on their own counter alone.  Without
        variables of the rule (those of goal_vars are the goal's), each in turn as a condition
        is closed, with a memo of closings that is that of the conditions where the bound is the
        closing's; the others all together by one run for values, those variables free, its
        first solution taken.  The values, and the equations closed, as conditions, each with
        its number in numbered; none where one stays open*)
      val equation_closing =
        {solver = #solver closing,
         bound = SOME (the_default (#condition_solver_step_limit options) (#bound closing))};
      val close_equation =
        closed_with
          (close_subgoal_by
            (equation_closing,
              if is_some (#bound closing) then simplified
              else Unsynchronized.ref Subgoals.empty));
      fun equations situation way around goal_vars numbered =
        let
          fun free_of eqs = without goal_vars (variables_of eqs);
          val (plain, with_vars) =
            List.partition (fn (_, eq) => no_variables (free_of [eq])) numbered;
          fun one [] acc = SOME (rev acc)
            | one ((i, eq) :: rest) acc =
                let val c = close_equation situation way around eq NONE
                in if holds c then one rest ((i, c) :: acc) else NONE end;
          fun run [] = SOME ((TVars.empty, Vars.empty), [])
            | run eqs =
                let val conditions = map #2 eqs in
                  (case
                    #solutions
                      (values_by equation_closing situation way around
                        {conditions = conditions, free = free_of conditions, watched = []})
                   of
                    {values = inst, closed} :: _ =>
                      SOME (inst,
                        map #1 eqs ~~
                          closed
                            (map (Envir.beta_eta_contract o Term_Subst.instantiate inst)
                              conditions))
                  | [] => NONE)
                end;
        in
          (case one plain [] of
            NONE => NONE
          | SOME closed_plain =>
              run with_vars |> Option.map (fn (inst, closed) => (inst, closed_plain @ closed)))
        end;

      (*a condition as it is given to the user, made in a situation of this search: as
        selector_equation leaves it, closed under the same hypotheses where that can be done;
        where it stays open, the latest attempt that reached a bound says so*)
      fun read situation (c as {cond, how, around, ...}: cond) : cond =
        if holds c then c
        else
          let
            val c' =
              closed situation start_way around cond
                (selector_equation (inside start_way situation) cond);
          in
            if holds c' orelse is_some (#how c') then c'
            else {cond = cond, simp = #simp c', closed = NONE, how = how, around = around}
          end;

      (*the forms of the goals told, each under the hypotheses in force at its goal, numbered*)
      val form_ids = Unsynchronized.ref (Termtab.empty: int Termtab.table);
      fun form_id t =
        (case Termtab.lookup (! form_ids) t of
          SOME n => n
        | NONE =>
            let val n = Termtab.size (! form_ids)
            in Unsynchronized.change form_ids (Termtab.update (t, n)); n end);

      (*A goal is told when a branch takes it up, once; that counts as one goal of the call,
        before any work on it: where a counter of goals refuses it, STOP.
        - Its form is made; the goal of a form has it already.  A search that the making
          starts gives up: where goals of this search are among its marks, the branch waits
          for the innermost of them, and the goal is told again later; else the goal cannot
          be told here.
        - Where the form is under way around this search, the goal cannot be told here.
        - A goal written otherwise than its form, where another goal of that form is under way
          on its branch, is the same goal written another way: it is tried through the goal of
          its form alone, and its own rules are not tried (4.5 of the search plan).  A goal
          under way of the goal's own key term is not another goal of its form: where no other
          goal of its form is under way, the kernel makes the goal wait for itself.  Taken for
          another goal, it would wait for the goal of its form; where nothing proves that one,
          the entries between the two would stay unsolved in one order of the premises of a
          rule and not in the other.
        The hypotheses in force at the goal are those of its own proposition*)
      fun tell (situation: goal Kernel.situation)
          (goal as {prop, of_form, told, unconditional, way, through_values, ...}: goal) =
        (case ! told of
          Told told' => told'
        | Untold _ =>
            let
              val _ = count way;
              val _ = Goal_Count.step ctxt;
              val form =
                (case of_form of
                  SOME form => form
                | NONE =>
                    (the (Intro.form_of_goal (inside way situation) prop) before check_goal_limit ())
                    handle GIVE_UP marks =>
                      let val (own, outer) = split_marks marks in
                        set_marks situation goal outer;
                        (case
                          find_first (fn (_, key) => member (op =) (map #2 own) key)
                            (#under_way situation)
                         of
                          SOME (_, key) => raise Kernel.WAIT key
                        | NONE => raise Kernel.ASIDE)
                      end);
              val around = stands_under thy (#outer goal) (#wrapper goal) prop;
              val hyps = #hyps around;
              val form_prop = Intro.form_prop form;
              val _ = note (form_book form_prop);
              val equation = if form_prop aconv prop then NONE else Intro.form_equation form;
              val _ =
                (case marks_at levels form_prop of
                  [] => ()
                | marks => (set_marks situation goal marks; raise Kernel.ASIDE));
              val n = form_id (Logic.list_implies (hyps, form_prop));
              fun formed only : source =
                {form = form, id = n,
                 from_form = Option.map (fn eq => {equation = eq, only = only}) equation};
              (*another goal of this form that is under way on the branch*)
              val in_full = key_term_of unconditional through_values (formed false) hyps prop;
              val same_form =
                if is_none equation then NONE
                else
                  #under_way situation |> get_first (fn (goal' as {prop = prop', ...}, _) =>
                    if #id (#source (told_of goal')) = n andalso
                      not (is_equal (Keys.Key.ord (key_term goal', in_full)))
                    then SOME prop' else NONE);
              val _ =
                if is_some equation andalso is_none same_form then
                  trace_goal trace ctxt (#params around) prop (fn show =>
                    " is also tried in its simplified form " ^ show form_prop)
                else ();
              val result = {source = formed (is_some same_form), around = around};
            in told := Told result; result end);

      (*The key terms, each with its key, a number.  served: for each proposition, the goals
        of it solved without conditions, each with the hypotheses in force at it, those that
        its solution uses, made when first needed, and its key.  A goal of a new key term is
        given the key of one of them whose solution uses only what is in force at it (its
        hypotheses are tested first: the uses are among them): solved already, that key is not
        entered again.
        A goal that is tried through its form only has a key term of its own (key_term)*)
      val keys = Unsynchronized.ref (Keys.empty: int Keys.table);
      val key_count = Unsynchronized.ref 0;
      val served =
        Unsynchronized.ref (Termtab.empty: (term list * term list lazy * int) list Termtab.table);
      fun key situation (goal as {prop, ...}: goal) =
        let
          val told = tell situation goal;
          val k = key_term goal;
        in
          (case Keys.lookup (! keys) k of
            SOME n => n
          | NONE =>
              let
                val hyps = #hyps (#around told);
                val by_served =
                  Termtab.lookup_list (! served) prop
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

      (*where the conditions of the result are closed: at the top goal, nothing under way*)
      val start_situation =
        {dist = start_dist, steps = start_steps, under_way = [], register = K (K true)};
      (*The equation of a hypothesis in force, of a wrapper or a premise in force, to what
        selector_equation makes of it, made once in this search for each, in start_situation:
        one that becomes True stays where it is, as True.  Where a counter of goals stops it, the
        hypothesis stays as written in this search*)
      val hyp_simp =
        Termtab.apply_unsynchronized_cache (fn h =>
          Option.map Lazy.value (selector_equation (inside start_way start_situation) h)
            handle Kernel.STOP => NONE);

      (*A goal of this search solved without conditions serves the goals of its proposition at
        which what its solution uses is in force*)
      fun solved (goal as {prop, ...}: goal) derivation =
        let
          val hyps = #hyps (#around (told_of goal));
          val n = the (Keys.lookup (! keys) (key_term goal));
        in
          Unsynchronized.change served
            (Termtab.cons_list (prop, (hyps, Lazy.lazy (fn () => uses hyps (derivation ())), n)))
        end;

      (*the names of the parameters that open_premise gives: fresh in the free variables of
        what this search reads at its place, which are the terms of its key in the cache*)
      val names =
        Unsynchronized.ref
          (Name.build_context
            (fold Term.declare_free_names (prop :: key_terms (cache_key_of args call ctxt0))));
      val distance_bound = Config.get ctxt max_search_distance;
      val max_solutions = Config.get ctxt max_solution_number;
      val nesting_bound = Config.get ctxt max_nesting_depth;
      (*a search that gives up while the selector Simpset rewrites a condition of this one goes
        through this one, with the marks of this one.  The top goal stands under the premises
        in force here, with no wrapper of its own*)
      (*the depth of the goal whose closing starts this search, one step above its start*)
      val from = start_dist + start_steps - 1;
      val _ = note (depth_book from);
      val searches_around = length levels;
      val _ = note (nesting_book searches_around);
      val found =
        if is_some around andalso
          (from >= distance_bound orelse searches_around > nesting_bound)
        then Kernel.Failed (Kernel.No_Plan {cut = NONE, unproved = []})
        else
          Kernel.search
           {key = key,
            steps =
              steps
               {close = fn situation => fn way => fn w => fn cond =>
                  closed situation way w cond NONE,
                close_known = fn situation => fn way => fn w => fn cond =>
                  closed_with known_subgoal situation way w cond NONE,
                memo_empty = fn () => Subgoals.is_empty (! simplified),
                values = if #instantiate_rule_variables options then SOME values else NONE,
                equations = equations, in_form = in_form,
                simplified_writing = simplified_writing,
                (*the top goal from simp, its form goal and its goal through value arguments*)
                from_simp =
                  fn ({way, ...}: goal) => from_simp andalso length way = length start_way,
                (*a step with values counts as one goal of the call, as a goal told does*)
                made = fn way => fn n => (count way; Goal_Count.charge n ctxt),
                discharged = discharging ctxt, trace = trace}
               ctxt names,
            solved = solved, simplify = read, as_written = I,
            judged =
              fn Kernel.Depth d => note (depth_book d) | Kernel.Leaps => note condition_book,
            trace = trace, unconditional = #unconditional,
            (*the wrapper of a goal with its hypotheses as they are shown*)
            reading =
              reading (fn {wrapper = {params, hyps}, ...}: goal =>
                {params = params,
                 hyps = hyps |> map (fn h =>
                   Intro.shown_hypothesis {hyp = h, simp = hyp_simp h})})}
           {max_search_distance = distance_bound, max_leaps = leaps,
            max_solution_number = max_solutions}
           {goal =
              goal_of start_way unconditional {params = [], hyps = local_prems} no_wrapper prop,
            dist = start_dist, steps = start_steps}
          handle GIVE_UP marks => raise GIVE_UP (union (op =) (outer_marks ()) marks);
      (*the premises in force as shown: of each the theorem of what hyp_simp makes of it, from
        the premise by its equation, or the premise where that is itself; none where every premise
        is shown as written.  Made once, where a second run on a literal is first wanted*)
      val prems_in_form =
        Lazy.lazy (fn () =>
          let val eqs = map (hyp_simp o Thm.prop_of) prem_thms in
            if forall is_none eqs then NONE
            else
              SOME (map2 (fn prem =>
                fn SOME eq => Thm.equal_elim (Lazy.force eq) prem | NONE => prem) prem_thms eqs)
          end);
      (*A literal of the result is closed here, with nothing under way, where no run has had it as
        it is shown: its proposition for the user under the premises in force as written.  Where
        that stays open, the result shows something otherwise than its rules write it
        (otherwise), and a premise is shown otherwise than written, it is run once more under the
        premises as shown, as the literal is (as a condition is tried once more as the rule
        writes it, 4.11 of the search plan); that theorem is brought back under the premises.
        Else what became of it: the first run's where it reached a bound, else the second's*)
      fun close_literal otherwise lit =
        let
          (*whether a run has had the literal as it is shown, under wrappers with hypotheses hyps:
            not one that joins solutions, whose steps had only the conditions that it joins; one
            that joins nothing where the hypotheses of its wrappers as shown were in force where
            its condition was read*)
          fun run_as_shown _ (Kernel.Or _) = false
            | run_as_shown hyps (Kernel.Under ({hyps = hyps', ...}: wrapper, lit')) =
                run_as_shown (hyps @ hyps') lit'
            | run_as_shown hyps (Kernel.Cond ({around, ...}: cond)) =
                subset (op aconv) (hyps, #hyps around);
          fun wrapped (Kernel.Under ({hyps, ...}: wrapper, lit')) = length hyps + wrapped lit'
            | wrapped _ = 0;
          (*a run on the literal under prems, theorems of the premises of its subgoal*)
          fun attempt prems =
            let
              val subgoal = Logic.list_implies (map Thm.prop_of prems, literal_prop lit);
              val (th, how) =
                close_subgoal start_situation start_way (length prems + wrapped lit, subgoal);
            in (th, Option.map (pair [subgoal]) how) end
            handle Kernel.STOP => (NONE, NONE);
          (*the theorem of a run under the premises as shown, under the premises in force*)
          fun from_forms forms th =
            Drule.implies_elim_list th forms
            |> Drule.implies_intr_list (map Thm.cprop_of prem_thms);
          fun second () = if Lazy.force otherwise then Lazy.force prems_in_form else NONE;
        in
          if run_as_shown [] lit then (NONE, NONE)
          else
            (case attempt prem_thms of
              (NONE, how) =>
                (case second () of
                  NONE => (NONE, how)
                | SOME forms =>
                    (case attempt forms of
                      (SOME th, how') => (SOME (from_forms forms th), how')
                    | (NONE, how') => (NONE, merge_options (how, how'))))
            | closed => closed)
        end;
      (*without a solution free of conditions, a search gives up where goals under way around
        it have kept goals of it untold or conditions of it open.  A branch that the kernel
        drops, or sets aside and never puts back, before it tells its goal leaves no mark: so
        whether a search gives up may depend on the order of the steps of a goal*)
      fun unless_untold result =
        (case outer_marks () of [] => result | marks => raise GIVE_UP marks);
      val (result, report) =
        (case unless_stopped found of
          Kernel.Found {derivation, conditions, ...} =>
            let
              val shown = derivation_of hyp_simp derivation;
              val otherwise = Lazy.lazy (fn () => shows_otherwise shown);
              val at_end = unless_stopped (map (close_literal otherwise) conditions);
            in
              if outermost_trace then
                trace_conditions ctxt
                  {steps = #bound closing, goals = #condition_solver_goal_limit options}
                  derivation (map_filter #2 at_end)
              else ();
              Intro.Found
               {value = {derivation = shown, closed = map_filter #1 at_end},
                (*nothing was to be collected where the result leaves no condition, nor where
                  one solution is all that is wanted*)
                cut_short =
                  out_of_goals () andalso not (null conditions) andalso max_solutions > 1}
              |> exists (is_none o #1) at_end ? unless_untold
              |> rpair (if trace then trace_applied ctxt shown else K ())
            end
        | Kernel.Failed failure =>
            if out_of_goals () then (Intro.Failed Intro.Stopped, K ())
            else
              (unless_untold (Intro.Failed Intro.No_Plan),
                (case failure of
                  Kernel.No_Plan {cut, unproved} =>
                    trace_unproved trace ctxt prop leaps cut unproved
                | Kernel.Stopped => K ())));
      val _ =
        if outermost_trace andalso #innermost (! book) > nesting_bound then
          trace_nesting ctxt prop nesting_bound
        else ();
    in
      (result,
        {keys = ! key_count, goals = the_default 0 (Goal_Count.count ctxt0) - goals_before,
         way = if out_of_goals () then ! counted else []},
        report, ! book)
    end;



(** the cache of the searches (WITH_CONCEPT_CACHE_PLAN.md) **)

type counts = {keys: int, goals: int, way: Intro.entry list};

(*A search as the cache keeps it (4.4 of the cache plan): what it gave; the simplifier steps
  that it counted on the counters open at its entrance; where it started, its distance and its
  number of steps added up, and how much deeper its book goes; how many searches stood around
  it, and how many more around the innermost one inside it; its distance, where its book has a
  step that leaves a condition; the forms of its book; the way that it, with the searches
  inside it, wrote last into counted, without the way of its top goal, where its book has one;
  the indexes of the variables of what it found that are not its goal's (left_indexes)*)
type record =
 {key: cache_key, result: found Intro.result * counts, steps: int, start: int, depth: int,
  searches_around: int, nested: int, conditional: int option, forms: unit Termtab.table,
  way: Intro.entry list option, left: int list lazy};

(*the terms of what a search found that are in hand without making a lazy value.  Every
  schematic variable of what it found stands in one of them: the theorem of a step concludes
  its goal from its premises, and an equation of the selector Simpset has no variable that its
  left side lacks*)
fun terms_in_hand ({derivation, closed}: found) =
  Intro.fold_derivation_terms {lazy = false} cons derivation (map Thm.prop_of closed);

(*whether a type variable, and a term variable, is not one of the goal prop*)
fun not_of_goal prop =
  let val keptT = Term.add_tvar_names prop [] and kept = Term.add_var_names prop []
  in (not o member (op =) keptT, not o member (op =) kept) end;

(*The schematic variables and type variables of what a search found that are not its goal's
  were left by rules and by solutions, each under an index that no other search has
  (Intro.fresh_index): these indexes, in their order*)
fun left_indexes prop found =
  let
    val (leftT, left) = not_of_goal prop;
    fun indexes t =
      (Term.fold_types o Term.fold_atyps)
        (fn TVar (ai as (_, i), _) => leftT ai ? insert (op =) i | _ => I) t #>
      Term.fold_aterms (fn Var (xi as (_, i), _) => left xi ? insert (op =) i | _ => I) t;
  in sort int_ord (fold indexes (terms_in_hand found) []) end;

(*What a record holds, as a search made anew would find it (4.9 of the cache plan): each of
  the indexes old (left_indexes) becomes a new one that no other search has, in their order.
  So a variable that a rule or a solution left is one of this result alone and stands to the
  others of the result as before, as after a search; nothing tells what the cache gives from
  what a search finds.  No lazy value is made (4.8 of the plan): its theorem gets the new
  indexes when it is made*)
fun renumbered ctxt prop old ({derivation, closed}: found) : found =
  let
    val (leftT, left) = not_of_goal prop;
    val maxidx = Term.maxidx_of_term prop;
    val table =
      Synchronized.var "concept_cache_indexes"
        (Inttab.make (map (fn i => (i, Intro.fresh_index maxidx)) old));
    (*an index that is not among old gets its new one here, so that the result stays one
      whatever the order in which its values are made: thm reads Thm.full_prop_of, whose
      flex-flex pairs terms_in_hand does not read*)
    fun index i =
      Synchronized.change_result table (fn tab =>
        (case Inttab.lookup tab i of
          SOME j => (j, tab)
        | NONE => let val j = Intro.fresh_index maxidx in (j, Inttab.update (i, j) tab) end));
    val typ =
      Term.map_atyps
        (fn TVar (ai as (a, i), S) => TVar (if leftT ai then (a, index i) else ai, S) | T => T);
    fun var (xi as (x, i), T) = Var (if left xi then (x, index i) else xi, T);
    val term = Term.map_types typ #> Term.map_aterms (fn Var v => var v | t => t);
    fun thm th =
      let
        val t = Thm.full_prop_of th;
        val instT =
          TVars.build (t |> (Term.fold_types o Term.fold_atyps)
            (fn TVar (v as (ai, _)) => leftT ai ? TVars.add (v, typ (TVar v)) | _ => I));
        val inst =
          Vars.build (t |> Term.fold_aterms
            (fn Var (xi, T) => left xi ? Vars.add ((xi, typ T), var (xi, typ T)) | _ => I));
      in
        if TVars.is_empty instT andalso Vars.is_empty inst then th
        else Thm.instantiate (Concept_Type.certify ctxt (instT, inst)) th
      end;
  in {derivation = Intro.map_derivation term thm derivation, closed = map thm closed} end;

fun as_anew ctxt prop left (result as (Intro.Found {value, cut_short}, counts)) =
      (case Lazy.force left of
        [] => result
      | old =>
          (Intro.Found {value = renumbered ctxt prop old value, cut_short = cut_short}, counts))
  | as_anew _ _ _ result = result;

(*the book of a record, moved to the place where it is given: its start, the number of searches
  around it*)
fun moved_book start searches_around
    ({depth, nested, conditional, way, forms, ...}: record) : book =
  {deepest = start + depth, innermost = searches_around + nested,
   conditional = is_some conditional, counted = is_some way, forms = forms};

(*the records of the searches of one execution, by their goals, the earliest first (4.10 of
  the cache plan)*)
structure Cache = Proof_Data
(
  type T = record list Termtab.table Synchronized.var option;
  fun init _ = NONE;
);

fun new_table () = SOME (Synchronized.var "concept_cache" Termtab.empty);

(*for the slot of the cache in Pure (Concept.cache_slot): a new table; one where none is; that
  with the simpset of the call noted; none; the table of another context*)
val _ =
  Theory.setup (Context.theory_map (Concept.Cache_Slot.add 0 (fn what => fn ctxt =>
    let
      fun table_if_none ctxt =
        if is_some (Cache.get ctxt) then ctxt else Cache.put (new_table ()) ctxt;
    in
      (case what of
        Concept.New_Table => Cache.put (new_table ()) ctxt
      | Concept.Table_If_None => table_if_none ctxt
      | Concept.Simp_Entry =>
          table_if_none (Concept_Type.note_call_simpset (Simplifier.simpset_of ctxt) ctxt)
      | Concept.No_Table => Cache.put NONE ctxt
      | Concept.Slot_Of from => Cache.put (Cache.get from) ctxt)
    end)));

(*under a trace the cache neither gives a search nor keeps it: the trace shows all that the
  call does (4.5 of the cache plan)*)
fun traced ctxt = Config.get ctxt Concept_Type.trace orelse Config.get ctxt Intro.extraction_trace;

(*for tests: without the cache, where false*)
val cache_for_tests = Config.declare_bool ("concept_fact_cache", \<^here>) (K true);

(*A search through the cache (4.5 to 4.7 of the cache plan).  A record of the goal and the key
  is given where it stands to this place as to its own: no form of its book is under way
  around; where its search fitted below concept_fact_max_search_distance, this one fits too,
  else this one starts where that one did; where it fitted within
  concept_fact_max_nesting_depth, this one fits too, else as many searches stand around this
  one as around that one; where its book has a step that leaves a condition, this one starts
  from that one's distance; the simplifier steps that it counted are within the room of the
  counters open here, and so are its goals, for a search inside another one, which counts them
  there.  The hit pays them, notes the book of the record, moved to this place (moved_book), as
  the search would have noted it, writes its way into counted, and gives what the record found
  with the variables that are not the goal's under new indexes (as_anew).  Else the search is
  made, on a meter of simplifier steps; it is kept where it gives its result, no form of its
  book is under way around, and no counter of simplifier steps open at its entrance has reached
  its bound*)
fun cached args (call as {levels, counted, books, ...}: around) ctxt0 prop =
  let fun without_book (found, counts, report, _: book) = (found, counts, report) in
    (case Cache.get ctxt0 of
      NONE => without_book (searched args call ctxt0 prop)
    | SOME table =>
        if traced ctxt0 orelse not (Config.get ctxt0 cache_for_tests) then
          without_book (searched args call ctxt0 prop)
        else
          let
            val key = cache_key_of args call ctxt0;
            val inner = is_some (Around.get ctxt0);
            val {dist = start_dist, steps = start_steps, way = start_way} = start_of levels;
            val start = start_dist + start_steps;
            val distance_bound = Config.get ctxt0 max_search_distance;
            val searches_around = length levels;
            val nesting_bound = Config.get ctxt0 max_nesting_depth;
            (*no form of a book is that of a goal under way around, as tell compares them*)
            fun apart forms = Termtab.forall (null o marks_at levels o #1) forms;
            fun usable ({key = key', result = (_, {goals, ...}), steps, start = start', depth,
                searches_around = searches_around', nested, conditional, forms, ...}: record) =
              same_key (key', key) andalso apart forms andalso
              (if start' + depth < distance_bound then start + depth < distance_bound
               else start = start') andalso
              (if searches_around' + nested <= nesting_bound
               then searches_around + nested <= nesting_bound
               else searches_around = searches_around') andalso
              (case conditional of SOME d => d = start_dist | NONE => true) andalso
              (not inner orelse room_for Goal_Count.room goals ctxt0) andalso
              room_for Simp_Steps.room steps ctxt0;
          in
            (case find_first usable (Termtab.lookup_list (Synchronized.value table) prop) of
              SOME (record as {result = result as (_, {goals, ...}), steps, way, left, ...}) =>
               (if inner then Goal_Count.charge goals ctxt0 else ();
                Simp_Steps.charge steps ctxt0;
                note books (moved_book start searches_around record);
                (case way of SOME w => if inner then counted := w @ start_way else () | NONE => ());
                (*a search that traces is never recorded: nothing is to be said here*)
                as_anew ctxt0 prop left result |> (fn (found, counts) => (found, counts, K ())))
            | NONE =>
                let
                  val _ = Option.app (ignore o Unsynchronized.inc) (Made_Counter.get ctxt0);
                  val (ctxt1, read_steps) = Simp_Steps.meter ctxt0;
                  val (found, counts, report,
                      {deepest, innermost, conditional, counted = wrote, forms}) =
                    searched args call ctxt1 prop;
                  val result = (found, counts);
                  val record: record =
                    {key = key, result = result, steps = read_steps (), start = start,
                     depth = deepest - start, searches_around = searches_around,
                     nested = innermost - searches_around,
                     conditional = if conditional then SOME start_dist else NONE, forms = forms,
                     way =
                      if wrote then
                        SOME (take (length (! counted) - length start_way) (! counted))
                      else NONE,
                     left =
                      Lazy.lazy (fn () =>
                        (case #1 result of
                          Intro.Found {value, ...} => left_indexes prop value
                        | Intro.Failed _ => []))};
                in
                  if apart forms andalso room_for Simp_Steps.room 0 ctxt0 then
                    Synchronized.change table
                      (Termtab.map_default (prop, []) (fn records => records @ [record]))
                  else ();
                  (found, counts, report)
                end)
          end)
  end;

(*A search in a context without Around is the outermost search of a call: the goals of the call
  count on a counter of its own, within concept_fact_goal_limit, and on no counter of its
  context; a search inside the call counts on the counters of its context.  The outermost
  search is outside the searches noted around it, and enters as a simp call does
  (Concept.simp_entry): the simpset of the context is noted as that of the call where none is,
  and there is a table of the cache for the call where none is open (4.10, 4.13 of the cache
  plan).  The goal is in beta-eta normal form (run)*)
fun run_normal args ctxt0 prop =
  if is_none (Intro.dest_fact (Proof_Context.theory_of ctxt0) prop) then
    (Intro.Failed Intro.Not_Concept_Goal, {keys = 0, goals = 0, way = []}, K ())
  else
    (if is_some (Around.get ctxt0) then Concept_Type.note_search ctxt0 else ();
     case Concept_Type.Search_Counter.get ctxt0 of
      SOME counter => (Unsynchronized.inc counter; raise Concept_Type.Search_Needed)
    | NONE =>
        if is_some (Around.get ctxt0) then cached args (around_of args ctxt0) ctxt0 prop
        else
          Goal_Count.counting_alone (Config.get ctxt0 goal_limit)
            (fn ctxt =>
              let val ctxt' = ctxt |> Concept_Type.outside_searches |> Concept.simp_entry
              in cached args (around_of args ctxt') ctxt' prop end) ctxt0
          |> (fn (result, goals) =>
               (Option.app (fn counter => counter := ! counter + goals) (Goals_Counter.get ctxt0);
                Exn.release result)));

(*What a search of the beta-eta normal form of prop has found, as found for prop: with one step
  more, from that normal form to prop.  The step is outside the kernel: no goal is told for it*)
fun as_given ctxt prop
      (Intro.Found {value = {derivation = {top, goals}, closed}: found, cut_short}) =
      let
        val step =
          Intro.Solution
           {entry = NONE,
            rule =
              Lazy.lazy (fn () =>
                rule_from_form (Drule.beta_eta_conversion (Thm.cterm_of ctxt prop))),
            discharged = [], premises = [Intro.Concept {params = [], hyps = [], goal = top}]};
        val derivation: Intro.derivation =
          {top = top + 1, goals = Inttab.update (top + 1, {goal = prop, solutions = [step]}) goals};
      in Intro.Found {value = {derivation = derivation, closed = closed}, cut_short = cut_short} end
  | as_given _ _ failed = failed;

(*The entrance of every search.  The rules of the table are in beta-eta normal form, so the
  search is that of the beta-eta normal form of the goal: every goal that it tells, keys, matches,
  keeps in the cache and shows is beta-eta normal.  A view or an instance on which the goal is
  written stays.  What it finds proves the goal as it was given (as_given)*)
fun run args ctxt prop0 =
  let
    val prop = Envir.beta_eta_contract prop0;
    val (result, counts, report) = run_normal args ctxt prop;
  in (if prop aconv prop0 then result else as_given ctxt prop0 result, counts, report) end;

(*max_distance: the greatest effective distance of a solution; else that of the option
  concept_fact_max_leaps, which is the least one not allowed.  closing: how the conditions are
  closed, unless the search is inside another one, whose closing it follows*)
fun with_conditions {max_distance, closing} ctxt prop =
  run
   {max_leaps = (case max_distance of SOME n => n + 1 | NONE => Config.get ctxt max_leaps),
    unconditional = false, closing = closing} ctxt prop;

(*the search itself is the call: report its result at once*)
fun search_with_counts args ctxt prop =
  let val (result, counts, report) = with_conditions args ctxt prop
  in report I; (result, counts) end;

fun search args ctxt prop = #1 (search_with_counts args ctxt prop);

(*The result; where a counter of goals has stopped the search, the way of what the call counted
  last, else none; and the trace of the result.  The caller supplies how a term is shown when
  it takes the solution or when the call as a whole has failed*)
fun search_with_way args ctxt prop =
  let val (result, {way, ...}, report) = with_conditions args ctxt prop
  in (result, way, report) end;

(*The lines that follow what a user is told where the counter of goals has stopped a search:
  they name the rules that may loop.  way: as search_with_way gives it.  Named are the rules
  that stand on the way more than once, the one applied most often first, of two applied
  equally often the one applied first on the way from the top goal; three at most; each with
  where it was declared (a fact of a proof has no such place).  "" where no rule is named*)
fun may_loop ctxt way =
  let
    fun same (e: Intro.entry, e': Intro.entry) = Thm.eq_thm_prop (#rule e, #rule e');
    val from_top = rev way;
    val named =
      distinct same from_top
      |> map (fn e => (e, length (filter (curry same e) from_top)))
      |> filter (fn (_, n) => n > 1)
      |> sort (rev_order o int_ord o apply2 #2)
      |> take 3 |> map #1;
    fun shown ({rule, pos, ...}: Intro.entry) =
      quote (Syntax.string_of_term ctxt (Thm.prop_of rule)) ^ Position.here pos;
  in
    (case named of
      [] => ""
    | [e] => "\nThe following rule may loop:\n  " ^ shown e
    | _ => "\nThe following rules may loop:" ^ implode (map (fn e => "\n  " ^ shown e) named))
  end;

(*a search without conditions: its result, and the way as search_with_way gives it*)
fun unconditional_with_way closing ctxt prop =
  let val (result, {way, ...}, _) =
    run {max_leaps = 1, unconditional = true, closing = closing} ctxt prop
  in (result, way) end;

fun search_unconditional closing ctxt prop =
  (case #1 (unconditional_with_way closing ctxt prop) of
    Intro.Found {value, ...} => SOME value
  | Intro.Failed _ => NONE);

(*for tests: the subgoal of a condition c of the top goal of a search that starts in ctxt, and
  what the run of the solver of the closing gives on it; outside any search, so as a search
  makes them only where the run starts none*)
fun closing_run_for_tests closing ctxt c =
  let
    val hyps = map Thm.prop_of (local_prem_thms ctxt);
    val subgoal = Intro.under {params = [], hyps = hyps} c;
    val goals = Config.get ctxt condition_solver_goal_limit;
  in
    (subgoal,
      (case
        run_solver closing goals (call_simpset ctxt) (fn marks => raise GIVE_UP marks) ctxt
          (length hyps, subgoal)
       of
        Gave result => SOME result
      | Reached _ => NONE))
  end;


(* the rules that a proof takes *)

(*not the rule of a step above: what is reported*)
type rule = {thm: thm, name: Thm_Name.T};

(*The rules that prove takes for what a search without conditions has found, each once, in the
  order of the proof from the conclusion down.  Each goal has one solution in such a derivation:
  nothing can ask less than a solution without conditions.  A step gives the
  entailments that the user registered between the concept of its rule and that of its goal, the
  last one first; its rule; then what each of its premises gives, first those that facts in hand
  have given (discharging).  An entry counts where it is a rule (Concept_Reasoner.is_rule).
  After all of these come the rules on the ways to the other entries (way_to), in the same order
  of the proof.  A step from the selector-normalized form of a goal, or from its beta-eta normal
  form (as_given), gives nothing, nor does a condition: the simplifier has closed it*)
fun rules_taken ctxt way_to ({derivation, ...}: found) : rule list =
  let
    val thy = Proof_Context.theory_of ctxt;
    val concept_of = #1 o the o Intro.dest_fact thy;
    (*each rule with whether a step of the search applies it*)
    fun entailed C D = map (pair true) (rev (Concept_Package.registered_in_search thy C D));
    fun applied (entry: Intro.entry) =
      if Intro.is_rule ctxt entry then [(true, {thm = #rule entry, name = #name entry})]
      else map (pair false) (way_to entry);
    fun in_hand (entry, steps) =
      maps (fn (C, D, []) => entailed C D | _ => []) (rev steps) @ applied entry;
    fun solution _ prop (Intro.Solution {entry, discharged, ...}) =
      let
        val step =
          (case entry of
            SOME entry' => entailed (#concept entry') (concept_of prop) @ applied entry'
          | NONE => []);
      in fold cons (step @ maps in_hand discharged) end;
    val (by_search, on_ways) =
      List.partition #1 (build_rev (fold_solutions solution derivation));
  in distinct (Thm.eq_thm_prop o apply2 #thm) (map #2 (by_search @ on_ways)) end;


(* the rules that apply to a proposition *)

(*The rules of the theory that the search would use on an instance of the pattern as a goal
  (Concept_Reasoner.instance_meeting), each once: those that it tries on the goal (rules_on);
  where the goal is its own form and has a value argument, those that the goal through value
  arguments reads (steps): of the entries at the key that meet it at its structure positions and
  not literally, those that tried_through_values keeps, each of whose argument equations its
  forms close or, as match_entry leaves it, to_closing takes (a variable of the pattern counting
  on the goal's side) or same_numerals closes, nothing being closed, the forms and the goal's
  side in its simplified writing made in ctxt, as the search at that place; then
  the entailments that the user registered by which it gets the concept of the goal; then the
  same for the form of the pattern, its variables fixed, where the two differ: a rule that only
  the form of an instance meets is not there*)
fun backward_rules ctxt pattern : rule list =
  let
    val thy = Proof_Context.theory_of ctxt;
    (*what ctxt holds beside the theory is at hand, and no rule*)
    val of_theory = Proof_Context.init_global thy;
    val instance_meeting = Intro.instance_meeting of_theory;
    fun rules_for own_form goal =
      let
        val (C, _, t) = the (Intro.dest_fact thy goal);
        val entries = Intro.theory_entries_for thy goal;
        fun matching (entry as {rule, ...}: Intro.entry) =
          let val (_, _, s) = the (Intro.dest_fact thy (Thm.concl_of rule)) in
            instance_meeting (s, t) goal
            |> Option.mapPartial (fn goal' => match of_theory false goal' entry)
          end;
        val (at_key, about_any_structure) =
          rules_on of_theory (K matching) (Seq.of_list entries);
        val literal = map #1 (Seq.list_of at_key);
        val through_values =
          if not own_form orelse null (Intro.value_args thy t) then []
          else
            let
              val q = Intro.structure_query thy t;
              val simplified =
                Termtab.apply_unsynchronized_cache
                  (Option.join o try (Intro.simplify_value ctxt));
              val numeral = Termtab.apply_unsynchronized_cache (numeral_writing ctxt);
              val tried = tried_through_values of_theory (fn () => map #rule literal);
              fun through_structure (entry as {rule, ...}: Intro.entry) =
                let val (_, _, s) = the (Intro.dest_fact thy (Thm.concl_of rule)) in
                  instance_meeting (s, q) goal |> Option.mapPartial (fn goal' =>
                    (case
                      Intro.match_entry of_theory
                        {trace = false, in_form = SOME (K (Intro.form_of_value_arg ctxt)),
                         goal_side = SOME (K simplified),
                         may_close = may_close ctxt (fn a => is_Free a orelse is_Var a) numeral}
                        goal' entry
                     of
                      Intro.Structure {forms, ...} =>
                        if tried (rule, forms) then SOME entry else NONE
                    | _ => NONE))
                end;
            in map_filter through_structure entries end;
      in
        map (fn {rule, name, ...} => {thm = rule, name = name})
          (literal @ map #1 (about_any_structure ()) @ through_values) @
        Concept_Package.registered_to thy C
      end;
  in
    (case Intro.form_of_goal ctxt pattern of
      SOME form =>
        let val (written, of_form) = (Envir.beta_eta_contract pattern, Intro.form_prop form) in
          (if written aconv of_form then rules_for true of_form
           else rules_for false written @ rules_for true of_form)
          |> distinct (Thm.eq_thm_prop o apply2 #thm)
        end
    | NONE => [])
  end;

(*the rules of the theory that assumption destruction would use on an instance of the pattern as
  a fact*)
val forward_rules: Proof.context -> term -> rule list = Intro.rules_on_fact;

end;
