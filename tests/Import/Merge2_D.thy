(*the two sides merged in the other order: the way of the theory that comes first, now the one
  through the block of w, stays*)
theory Merge2_D
  imports Merge2_B Merge2_A
begin

lemma (in m0) r_d [concept_export]: "x \<in> m0.carrier \<S> \<Longrightarrow> x \<in> m0.carrier \<S> \<or> x = x \<or> x = x"
  sorry

concept_instance wn3: w
  where carrier = "{9::nat}" (transparent)
  by -

ML \<open>
local

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "merge2d_test.out");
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

val _ = List.app (fn {rule, ...} => out ("  note of w: " ^ shown rule)) notes;
val _ = check "the rule after the merge comes by one way, that of the theory that comes first"
  (case at_part "\<or> ?x = ?x \<or> ?x = ?x" of
    [{id = Concept_Import.Made (n1, Concept_Import.Own _), ...}] => ends "w.v.part" n1
  | _ => false);
val _ = check "a global instance of the first theory has it"
  (has "Merge2_B.wj" ["concept (m0.part (w.v wj) ?A)", "\<or> ?x = ?x \<or> ?x = ?x"]);
val _ = check "a site declared after the merge has it"
  (has "Merge2_D.wn3" ["concept (m0.part (w.v wn3) ?A)", "\<or> ?x = ?x \<or> ?x = ?x"]);
(*the note that the view has made by the other way is not valid: its record is found*)
val _ = check "a site declared after the merge has one name for a rule from before it, by the way that stays"
  (case names "wn3" ["concept (m0.part (w.v wn3) ?A)", "\<or> ?x \<noteq> ?x"] of
    [name] => (out ("  name at wn3: " ^ name); String.isSubstring ".w.v.part." name)
  | found => (out ("  names at wn3: " ^ commas found); false));
val _ = out ("failures: " ^ string_of_int (length (! failures)));
val _ = if null (! failures) then () else error ("merge2d_test: " ^ commas (rev (! failures)));

end
\<close>

text \<open>both theories that declare rd again: the sites of all three stay open, each with the rules
  of the other theory; import_concept opens nothing more (2.5)\<close>

ML \<open>
fun open_sites base =
  Concept_Import.site_names \<^theory> |> filter (fn name =>
    hd (space_explode " " name) = base andalso Concept_Import.is_open \<^theory> name);
fun held_at site part =
  Concept_Import.copies_at \<^theory> site |> exists (fn {copy, ...} =>
    String.isSubstring part
      (XML.content_of (YXML.parse_body (Syntax.string_of_term \<^context> (Thm.prop_of copy)))));
\<close>

ML \<open>val m5_sites = Concept_Import.site_names \<^theory>\<close>

import_concept (in m5) rd

ML \<open>
local val sites = open_sites "Merge2_Base.m5.rd" in
  val _ = \<^assert> (length sites = 3 andalso Concept_Import.site_names \<^theory> = m5_sites);
  val _ = \<^assert> (exists (fn site => held_at site "t5 (- (?A \<union> ?A))") sites);
  val _ = \<^assert> (exists (fn site => held_at site "t5 (?A \<inter> ?A)") sites);
end
\<close>

end
