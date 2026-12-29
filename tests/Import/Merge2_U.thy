(*merged with a theory without part: part takes the rule of that theory at the merge, and the
  view brings it to w*)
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
(*one such name, and it has this part*)
fun one_name site parts way =
  let val found = names site parts in
    out ("  names at " ^ site ^ ": " ^ commas found);
    (case found of [name] => String.isSubstring way name | _ => false)
  end;

in

val _ = List.app (fn {rule, ...} => out ("  note of w: " ^ shown rule)) notes;
val _ = check "the rule of the theory without part comes through the view and part"
  (at_part "\<or> ?x = id ?x" |> exists (fn {id, ...} =>
    (case id of
      Concept_Import.Made (n1, Concept_Import.Made (n2, Concept_Import.Own _)) =>
        ends "w.v" n1 andalso ends "m0.part" n2
    | _ => false)));
val _ = check "a site declared after the merge has that rule"
  (one_name "wu" ["concept (m0.part (w.v wu) ?A)", "\<or> ?x = id ?x"] ".w.v.m0.part.");
val _ = out ("failures: " ^ string_of_int (length (! failures)));
val _ = if null (! failures) then () else error ("merge2u_test: " ^ commas (rev (! failures)));

end
\<close>

end
