(*  Title:      concept_import_trigger.ML

Copies of rules made on demand for Sledgehammer: for the structures that a goal and its proof
speak of, the rules of their concepts among the facts are offered to MePo as they read there, and
the copies are made of those that MePo accepts.  Each is named by r[of_concept "D t"], so that a
proof text does not depend on what is remembered here.  Also what such a name gives, for a tool
that shows a rule on a structure.
*)

signature CONCEPT_IMPORT_TRIGGER =
sig
  val candidates: Proof.context -> term list -> Sledgehammer_Fact.lazy_fact list ->
    Sledgehammer_MePo.candidate list
  (*The copy of a rule at a concept fact "D t", perhaps under parameters and conditions, and how a
    proof text names it: by the name that it has at a site; else, attribute being given, by that
    attribute on the rule.  Not recorded as a use; none where the copy says nothing new*)
  val copy_at: Proof.context -> {rule: thm, concept_fact: term} ->
    {copy: thm, name: Thm_Name.T, attribute: string option} option
end;

structure Concept_Import_Trigger: CONCEPT_IMPORT_TRIGGER =
struct

(*the attribute that gives the copy at a concept fact, as a text that reads back*)
fun attribute_of ctxt prop =
  Concept_Type.text_of Roundtrip_Syntax.string_of_prop ctxt prop
  |> Option.map (fn text => "of_concept " ^ Symbol_Pos.quote_string_qq text);

(*at most so many candidates are offered, the first of the order*)
val max_candidates = 256;

(*by the name and not by the stature: auto_sledgehammer marks every fact Local*)
fun is_global (_, th) =
  let val (name, _) = Concept_Package.name_hint th
  in name <> "" andalso is_none (Long_Name.dest_local name) end;

(*In the order of their use: those first whose conclusion may be what the goal needs, then those
  that were used before on a structure with this skeleton, then the shorter ones.  Left out are
  rules that have a copy with a name there; that read a value there which the goal does not have,
  unless the proof itself speaks of the structure or the rule was used before; whose copy is known
  to say nothing new, or states the same as a fact of the proof or a copy with a name, perhaps one
  on another structure*)
fun candidates ctxt goal facts =
  let
    val (global, local_facts) = List.partition is_global facts;
    (*no rule to offer, as at auto_sledgehammer's stage of local facts: no structure is sought*)
    val structures =
      if null global then []
      else Concept_Match.structures ctxt {goal = goal, facts = map #2 local_facts};
  in
    if null structures then []
    else
      let
        val thy = Proof_Context.theory_of ctxt;
        val matches = Concept_Match.matches ctxt {goal = goal, structures = structures};
        val normal = Sledgehammer_Fact.normalize_vars;
        (*beta-eta-contracted, as the statements that are looked up in it*)
        val known =
          Termset.make (map (normal o Envir.beta_eta_contract o Thm.prop_of)
            (map #2 local_facts @ filter Concept_Import.is_imported (map #2 global)));
        val attribute_of =
          Cache.create Termtab.empty Termtab.lookup Termtab.update (attribute_of ctxt);
        fun offer ((name, _), rule)
            ({goal_structure = {from_proof, ...}, concept, part, missing, fact, estimate}
              : Concept_Match.match) =
          let
            val place =
              {rule = Concept_Package.name_hint rule, concept = concept, term = part};
            val prop = HOLogic.mk_Trueprop (Concept_Type.holds concept part);
            val used = Concept_Import_Cache.is_used ctxt place;
            fun has_name () =
              is_some
                (Concept_Import.name_of_copy thy (Concept_Import.concept_premise thy rule) rule
                  prop);
            fun make () =
              let
                val th = Lazy.force fact;
                val copy = Concept_Import.of_concept_copy ctxt Position.none th rule;
                val new =
                  Concept_Import.says_something_new ctxt {general = rule, copy = copy, fact = th};
                val _ =
                  Concept_Import_Cache.record_copy ctxt place rule
                    (if new then SOME copy else NONE);
              in copy end;
            (*a copy made before is stated as the estimate is, beta-eta-contracted: MePo's score
              depends on the form*)
            fun candidate copy {prop = estimated, applies, size} =
              let
                val statement =
                  the_default estimated (Option.map (Envir.beta_eta_contract o Thm.prop_of) copy)
              in
                if Termset.member known (normal statement) then NONE
                else
                  attribute_of prop |> Option.map (fn attribute =>
                    ((applies, used, size), fn order =>
                      {name =
                        fn () => Sledgehammer_Util.add_attribs_to_name ctxt attribute (name ()),
                       thm = (case copy of SOME th => Lazy.value th | NONE => Lazy.lazy make),
                       prop = statement,
                       stature = (ATP_Problem_Generate.Global, ATP_Problem_Generate.General),
                       apart =
                        SOME
                         {theory = hd (Long_Name.explode (#1 (#rule place))), order = order}}))
              end;
          in
            if (missing = 0 orelse from_proof orelse used) andalso not (has_name ()) then
              (case Concept_Import_Cache.copy_made ctxt place rule of
                SOME NONE => NONE
              | made => Option.mapPartial (candidate (Option.join made)) (Lazy.force estimate))
            else NONE
          end;
        fun first x = bool_ord o swap o apply2 x;
      in
        global |> maps (fn fact => map_filter (offer fact) (matches (#2 fact)))
        |> sort (first (#1 o #1) ||| first (#2 o #1) ||| int_ord o apply2 (#3 o #1))
        |> take max_candidates
        |> map_index (fn (order, (_, candidate)) => candidate order)
      end
  end;

(*before the first round, as the other facts that MePo accepts do not show structures*)
val _ =
  Theory.setup (Context.theory_map (Sledgehammer_MePo.add_trigger "concept_import"
    (fn {ctxt, hyp_ts, concl_t, accepted, facts, ...} =>
      if null accepted andalso Config.get ctxt Sledgehammer_MePo.max_apart > 0
      then candidates ctxt (concl_t :: hyp_ts) facts else [])));

fun copy_at ctxt {rule, concept_fact} =
  let
    val thy = Proof_Context.theory_of ctxt;
    val fact =
      Raw_Simplifier.norm_hhf ctxt (Concept_Fact.prove_prop ctxt (concept_fact, Position.none));
    val i = Concept_Import.concept_premise thy rule;
  in
    (case Concept_Import.name_of_copy thy i rule (Thm.prop_of fact) of
      SOME name =>
        SOME {copy = Global_Theory.get_thm_name thy (name, Position.none), name = name,
          attribute = NONE}
    | NONE =>
        let val copy = Concept_Import.of_concept_copy ctxt Position.none fact rule in
          if Concept_Import.says_something_new ctxt {general = rule, copy = copy, fact = fact}
          then
            attribute_of ctxt concept_fact |> Option.map (fn attribute =>
              {copy = copy, name = Concept_Package.name_hint rule, attribute = SOME attribute})
          else NONE
        end)
  end;

end;
