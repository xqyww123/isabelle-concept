(*merged after a theory whose way is the other one: the way of the first stays, and the note
  that the view has passed under the record of its own theory is judged again, so the rule
  comes by the way that stays*)
theory Merge2_U
  imports Merge2_A Merge2_T
begin

concept_instance wu: w
  where carrier = "{2::nat}" (transparent)
  by -

ML \<open>
local

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "merge2u_test.out");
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
val notes = Concept_Import.notes_of thy (Sign.intern_const thy "w");
fun at_part text =
  filter (fn {rule, ...} =>
    String.isSubstring "concept (m0.part (w.v" (shown rule) andalso
      String.isSubstring text (shown rule)) notes;
fun ends s name = String.isSuffix ("." ^ s) (hd (space_explode " " name));
fun has name parts =
  Concept_Import.copies_at thy name
  |> exists (fn {copy, ...} => forall (fn part => String.isSubstring part (shown copy)) parts);

in

val _ = List.app (fn {rule, ...} => out ("  note of w: " ^ shown rule)) notes;
val _ = check "the rule that the view passed in its theory comes by the way that stays"
  (at_part "\<or> ?x = id ?x" |> exists (fn {id, ...} =>
    (case id of
      Concept_Import.Made (n1, Concept_Import.Made (n2, Concept_Import.Own _)) =>
        ends "w.v" n1 andalso ends "m0.part" n2
    | _ => false)));
val _ = check "a site declared after the merge has that rule"
  (has "Merge2_U.wu" ["concept (m0.part (w.v wu) ?A)", "\<or> ?x = id ?x"]);
val _ = out ("failures: " ^ string_of_int (length (! failures)));
val _ = if null (! failures) then () else error ("merge2u_test: " ^ commas (rev (! failures)));

end
\<close>

end
