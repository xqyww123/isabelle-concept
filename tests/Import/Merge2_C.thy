(*the two sides merged: the group has one way, that of the theory that comes first, and a rule
  that comes later reaches the concept w once, and every site that reads the table of w; not
  committed*)
theory Merge2_C
  imports Merge2_A Merge2_B
begin

lemma (in m0) r_b [concept_export]: "x \<in> m0.carrier \<S> \<Longrightarrow> x \<in> m0.carrier \<S> \<or> x = x"
  sorry

text \<open>a rule of the concept by a name that an earlier theory has used and marked: the name
  now means this rule, and a site declared afterwards binds its copy alone by the name\<close>

lemma (in m0) r_a [concept_export]: "x \<in> m0.carrier \<S> \<Longrightarrow> x \<in> m0.carrier \<S> \<or> id x \<noteq> x"
  sorry

concept_instance mh: m0
  where carrier = "{4::nat}" (transparent)
  by -

text \<open>a site declared after the merge\<close>

concept_instance wn2: w
  where carrier = "{8::nat}" (transparent)
  by -

text \<open>an instance of the concept of the other side that has a view onto w, declared after the
  merge: of the two notes that the view has made of one rule, one before the merge by the
  other way and one after it by the way that stays, it takes the latter\<close>

concept_instance qn: q0
  where carrier = "{3::nat}" (transparent)
  by -

ML \<open>
local

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "merge2_test.out");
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
(*the copies of a site that have every part*)
fun copies name parts =
  Concept_Import.copies_at thy name
  |> filter (fn {copy, ...} => forall (fn part => String.isSubstring part (shown copy)) parts);
fun has name parts = not (null (copies name parts));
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
val _ =
  Concept_Import.site_names thy |> List.app (fn name =>
    (out ("site " ^ name);
     List.app (fn {copy, sources, ...} =>
       out ("  copy: " ^ shown copy ^ "   [" ^ commas (map (#1 o Token.name_of_src) sources) ^ "]"))
       (Concept_Import.copies_at thy name)));
val _ = check "the rule from before the merge came by both ways, one on each side"
  (length (at_part "\<or> ?x \<noteq> ?x") = 2);
(*the checks see which way stays; the form in which a group is recorded (mk_group) shows in
  none of them*)
val _ = check "the rule after the merge comes by one way, that of the theory that comes first"
  (case at_part "\<or> ?x = ?x" of
    [{id = Concept_Import.Made (n1, Concept_Import.Made (n2, Concept_Import.Own _)), ...}] =>
      ends "w.v" n1 andalso ends "m0.part" n2
  | _ => false);
val _ =
  check "of two marked rules of one name, the copy of the one that the name means has the name"
    (case try (Proof_Context.get_thms ctxt) "mh.r_a" of
      SOME [th] => (out ("  mh.r_a: " ^ shown th); String.isSubstring "\<or> id ?x \<noteq> ?x" (shown th))
    | SOME ths => (out ("  mh.r_a: " ^ string_of_int (length ths) ^ " theorems"); false)
    | NONE => (out "  mh.r_a: no such fact"; false));
val _ = check "a global instance of the other side has the rule after the merge"
  (has "Merge2_B.wj" ["concept (m0.part (w.v wj) ?A)", "\<or> ?x = ?x"]);
val _ = check "a view of the other side onto w has the rule after the merge"
  (has "Merge2_B.q0.q" ["concept (m0.part (w.v (q0.q", "\<or> ?x = ?x"]);
val _ = check "a site declared after the merge has the rule of the other side"
  (has "Merge2_C.wn2" ["concept (m0.part (w.v wn2) ?A)", "\<or> id ?x = ?x"]);
(*r_B is the marked rule from before the merge whose name no later rule has taken*)
val _ = check "a site of the concept of that view, declared after the merge: one name for a rule from before it"
  (one_name "qn" ["concept (m0.part (w.v (q0.q qn)) ?A)", "\<or> id ?x = ?x"] ".w.v.m0.part.");
val _ = check "a site that both sides changed: the declaration of a copy held on both, once"
  (case copies "Merge2_Base.mb" ["t2 {1} ?x"] of
    [{sources, ...}] => length sources = 1
  | _ => false);
val _ = out ("failures: " ^ string_of_int (length (! failures)));
val _ = if null (! failures) then () else error ("merge2_test: " ^ commas (rev (! failures)));

end
\<close>

text \<open>an instance of m2 by the name of the instance of m1 in Merge2_A\<close>

concept_instance gz: m2
  where carrier = "{16::nat}" (transparent)
  by -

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


text \<open>an instance declared under a path of the theory, with a lemma of its own by the name of a
  rule that its concept has marked: Merge2_E reads that name\<close>

setup \<open>Sign.mandatory_path "alg"\<close>

concept_instance ab: m0
  where carrier = "{6::nat}" (transparent)
  by -

context alg.ab begin
lemma r_b: "(6::nat) \<in> {6} \<or> False"
  by simp
end

setup \<open>Sign.local_path\<close>

end
