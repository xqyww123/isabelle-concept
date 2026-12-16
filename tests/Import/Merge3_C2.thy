(*merged with the side that opens the way through the block of w3, this side first: its way
  stays*)
theory Merge3_C2
  imports Merge3_A2 Merge3_B
begin

lemma (in m3) r3 [concept_export]: "x \<in> m3.carrier \<S> \<Longrightarrow> x \<in> m3.carrier \<S> \<or> x = x"
  sorry

ML \<open>
local

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "merge3c2_test.out");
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
val notes = Concept_Import.notes_of thy (Sign.intern_const thy "w3");
fun at_part text =
  filter (fn {rule, ...} =>
    String.isSubstring "concept (m3.part (w3.v" (shown rule) andalso
      String.isSubstring text (shown rule)) notes;
fun ends s name = String.isSuffix ("." ^ s) (hd (space_explode " " name));
fun has name parts =
  Concept_Import.copies_at thy name
  |> exists (fn {copy, ...} => forall (fn part => String.isSubstring part (shown copy)) parts);

in

val _ = List.app (fn {rule, ...} => out ("  note of w3: " ^ shown rule)) notes;
val _ = check "the rule comes by the view, the way of the theory that ended after the opening"
  (case at_part "\<or> ?x = ?x" of
    [{id = Concept_Import.Made (n1, Concept_Import.Made (n2, Concept_Import.Own _)), ...}] =>
      ends "w3.v" n1 andalso ends "m3.part" n2
  | _ => false);
val _ = out ("failures: " ^ string_of_int (length (! failures)));
val _ = if null (! failures) then () else error ("merge3c2_test: " ^ commas (rev (! failures)));

end
\<close>

end
