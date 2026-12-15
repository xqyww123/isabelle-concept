(*the two merges merged: the way of the first stays, and the rule that the second has added
  comes by it*)
theory Merge2_E
  imports Merge2_C Merge2_D
begin

concept_instance we: w
  where carrier = "{7::nat}"
  by -

ML \<open>
local

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "merge2e_test.out");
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
fun ends s name = String.isSuffix ("." ^ s) name;
fun has name parts =
  Concept_Import.copies_at thy name
  |> exists (fn {copy, ...} => forall (fn part => String.isSubstring part (shown copy)) parts);

in

val _ = List.app (fn {rule, ...} => out ("  note of w: " ^ shown rule)) notes;
val _ = check "the rule of the second merge comes by the way of the first"
  (at_part "\<or> ?x = ?x \<or> ?x = ?x" |> exists (fn {id, ...} =>
    (case id of
      Concept_Import.Made (n1, Concept_Import.Made (n2, Concept_Import.Own _)) =>
        ends "w.v" n1 andalso ends "m0.part" n2
    | _ => false)));
val _ = check "a site declared after it has that rule"
  (has "Merge2_E.we" ["concept (m0.part (w.v we) ?A)", "\<or> ?x = ?x \<or> ?x = ?x"]);
val _ = check "a site of the first merge has that rule"
  (has "Merge2_C.wn2" ["concept (m0.part (w.v wn2) ?A)", "\<or> ?x = ?x \<or> ?x = ?x"]);
val _ = out ("failures: " ^ string_of_int (length (! failures)));
val _ = if null (! failures) then () else error ("merge2e_test: " ^ commas (rev (! failures)));

end
\<close>

end
