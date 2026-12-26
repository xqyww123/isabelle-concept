(*  Title:      concept_import_cache.ML

What proofs and Sledgehammer have done with the copies of rules on structures: which rules were
used on which skeletons of structures, and the copies that were made, or a refusal where a copy
says nothing new.
The premise selection of Sledgehammer reads it (concept_import_trigger.ML); no attribute does, so
the meaning of a proof text does not depend on it.  Ordinary state of the ML process: an image of
a session keeps what was recorded while the session was built.
*)

signature CONCEPT_IMPORT_CACHE =
sig
  val enabled: bool Config.T
  (*a rule, by the name of its theorem, on a structure term of a concept, as the selector Simpset
    writes the term*)
  type place = {rule: Thm_Name.T, concept: string, term: term}
  val record_use: Proof.context -> place -> unit
  val is_used: Proof.context -> place -> bool
  (*the copy made of the rule given; none where it says nothing new.  It stands only for a rule
    that states what that rule states*)
  val record_copy: Proof.context -> place -> thm -> thm option -> unit
  val copy_made: Proof.context -> place -> thm -> thm option option
  val reset: unit -> unit  (*for tests*)
end;

structure Concept_Import_Cache: CONCEPT_IMPORT_CACHE =
struct

val enabled = Attrib.setup_config_bool \<^binding>\<open>concept_import_cache\<close> (K true);

type place = {rule: Thm_Name.T, concept: string, term: term};


(* tables that forget what was not used for longest *)

structure Places =
  Table(type key = Thm_Name.T * term val ord = prod_ord Thm_Name.ord Term_Ord.fast_term_ord);

val max_size = 1024;

fun update k x tab =
  let
    val tab' = Places.update (k, (Time.now (), x)) tab;
    fun older (entry as (_, (time, _))) (SOME (oldest as (_, (time', _)))) =
          SOME (if time < time' then entry else oldest)
      | older entry NONE = SOME entry;
  in
    if Places.size tab' <= max_size then tab'
    else Places.delete (#1 (the (Places.fold older tab' NONE))) tab'
  end;

(*made: the theory that the copy was made in, its selector Simpset, the statement of the rule
  that it was made of, and the copy*)
val cache =
  Synchronized.var "Concept_Import_Cache"
   {used = Places.empty: (Time.time * unit) Places.table,
    made =
      Places.empty:
        (Time.time *
          {simpset: simpset, theory: Context.theory_id, statement: term, copy: thm option})
        Places.table};

fun change_used f =
  Synchronized.change cache (fn {used, made} => {used = f used, made = made});
fun change_made f =
  Synchronized.change cache (fn {used, made} => {used = used, made = f made});

fun reset () = Synchronized.change cache (K {used = Places.empty, made = Places.empty});


(* uses *)

(*the rule and the skeleton of the structure term (Concept_Type.skeleton: its instances and views
  with a variable of its own for each argument), without types: what is used at int_mod 5 counts
  at int_mod 7 as well, and at every type*)
fun skeleton_key ctxt ({rule, concept, term}: place) =
  (rule,
    Concept_Type.holds concept (#1 (Concept_Type.skeleton (Proof_Context.theory_of ctxt) term 0))
    |> Term.map_types (K dummyT));

fun record_use ctxt place =
  if Config.get ctxt enabled then change_used (update (skeleton_key ctxt place) ()) else ();

fun is_used ctxt place =
  Config.get ctxt enabled andalso
    Places.defined (#used (Synchronized.value cache)) (skeleton_key ctxt place);


(* copies *)

(*only on a closed structure term: another one means something else in another context*)
fun key ({rule, concept, term}: place) =
  if null (Term.add_frees term []) andalso null (Term.add_vars term [])
  then SOME (rule, Concept_Type.holds concept term) else NONE;

(*the selector Simpset of the theory, with which copies are made, not that of a block*)
fun theory_simpset thy = Concept_Type.selector_simpset_of (Proof_Context.init_global thy);

fun record_copy ctxt place rule copy =
  (case key place of
    SOME k =>
      if Config.get ctxt enabled andalso forall (null o Thm.hyps_of) (the_list copy) then
        let val thy = Proof_Context.theory_of ctxt in
          change_made (update k
           {simpset = theory_simpset thy, theory = Context.theory_id thy,
            statement = Thm.prop_of rule, copy = Option.map Thm.trim_context copy})
        end
      else ()
  | NONE => ());

(*a copy stands in the theories that have the one that it was made in, as long as the selector
  Simpset is the same, and for a rule that states what the rule that it was made of states*)
fun copy_made ctxt place rule =
  if Config.get ctxt enabled then
    key place |> Option.mapPartial (fn k =>
      Places.lookup (#made (Synchronized.value cache)) k
      |> Option.mapPartial (fn (_, entry as {simpset, theory, statement, copy}) =>
          let
            val thy = Proof_Context.theory_of ctxt;
            (*a hit refreshes its entry only while it is still the one read*)
            fun touch (_, current) =
              if pointer_eq (entry, current) then (Time.now (), current) else raise Places.SAME;
          in
            if Context.subthy_id (theory, Context.theory_id thy) andalso
              pointer_eq (simpset, theory_simpset thy) andalso statement aconv Thm.prop_of rule
            then
             (change_made (Places.map_entry k touch);
              SOME (Option.map (Thm.transfer thy) copy))
            else NONE
          end))
  else NONE;

end;
