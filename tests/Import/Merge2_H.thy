(*A view that only the later theory of a merge has (q0.q of Merge2_B): a theory that lacks a
  site has passed nothing there, so the view is taken through the notes of the other theory,
  and a site of its concept declared after the merge has the rule from before it once*)
theory Merge2_H
  imports Merge2_U Merge2_D
begin

concept_instance qh: q0
  where carrier = "{6::nat}" (transparent)
  by -

ML \<open>
local

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "merge2h_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);
fun out s =
  (Unsynchronized.change lines (cons s); File.write out_path (cat_lines (rev (! lines)) ^ "\n"));
val thy = \<^theory>;
val ctxt = \<^context>;
(*printed with the uncheck phase of Isabelle alone, which contracts abbreviations, so that the
  notation of a library does not change what a check reads*)
fun shown th =
  Syntax.unparse_term (Config.put show_types false ctxt)
    (singleton (Proof_Context.standard_term_uncheck ctxt) (Thm.prop_of th))
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of;
fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));
(*the names of the facts below a site that are one theorem with every part*)
fun names site parts =
  Facts.dest_static false [] (Global_Theory.facts_of thy)
  |> map_filter (fn (name, ths) =>
      (case ths of
        [th] =>
          if String.isSubstring ("." ^ site ^ ".") name andalso
            forall (fn part => String.isSubstring part (shown th)) parts
          then SOME name else NONE
      | _ => NONE));

in

val _ =
  List.app (fn {rule, ...} => out ("  note of q0: " ^ shown rule))
    (Concept_Import.notes_of thy (Sign.intern_const thy "q0"));
val _ = check "a site of the concept of a view that only the later theory has: one name for a rule from before the merge"
  (case names "qh" ["concept (m0.part (w.v (q0.q qh)) ?A)", "\<or> ?x \<noteq> ?x"] of
    [name] => (out ("  name at qh: " ^ name); String.isSubstring ".w.v.m0.part." name)
  | found => (out ("  names at qh: " ^ commas found); false));
(*Merge2_D is a merge and Merge2_T has never been through one, so Completed of Merge2_D, its own
  name, reaches a theory begun on both unmerged: the sites are caught up there all the same*)
val _ = check "a theory on Merge2_D and Merge2_T: r_T comes through part"
  (let
    val dt =
      Theory.begin_theory ("Merge2_DT", Position.none)
        (map (Context.get_theory {long = false} thy) ["Merge2_D", "Merge2_T"]);
    fun made_from_r_T ({id, rule, ...}: Concept_Import.note) =
      (case id of
        Concept_Import.Made (site, Concept_Import.Own _) =>
          site = "Merge2_A.m0.part" andalso String.isSubstring "\<or> ?x = id ?x" (shown rule)
      | _ => false);
  in
    (case filter made_from_r_T (Concept_Import.notes_of dt (Sign.intern_const thy "m0")) of
      [] => (out "  no note of m0 made at part from r_T"; false)
    | found => (List.app (fn {rule, ...} => out ("  note of m0 made at part: " ^ shown rule)) found;
        true))
  end);
val _ = out ("failures: " ^ string_of_int (length (! failures)));
val _ = if null (! failures) then () else error ("merge2h_test: " ^ commas (rev (! failures)));

end
\<close>

end
