(*A view that only the later theory of a merge has: under the record of its own theory it has
  passed the notes of the way that the merge keeps.  A theory that lacks a site has passed
  nothing there, so the view is taken through them, and a site of its concept declared after
  the merge has the rule by the way that stays*)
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
val _ = check "a site of the concept of a view that only the later theory has: one name for a rule from before the merge, by the way that stays"
  (case names "qh" ["concept (m0.part (w.v (q0.q qh)) ?A)", "\<or> ?x \<noteq> ?x"] of
    [name] => (out ("  name at qh: " ^ name); String.isSubstring ".w.v.m0.part." name)
  | found => (out ("  names at qh: " ^ commas found); false));
val _ = out ("failures: " ^ string_of_int (length (! failures)));
val _ = if null (! failures) then () else error ("merge2h_test: " ^ commas (rev (! failures)));

end
\<close>

end
