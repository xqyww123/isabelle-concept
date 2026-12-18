(*one side: the instance in the concept is opened in the block of its concept, so the view of
  w brings its rules*)
theory Merge2_A
  imports Merge2_Base
begin

import_concept (in m0) part

text \<open>instances by names that another theory has: gx that of Merge2_Base, gy that of Merge2_B;
  gz has that of an instance of m2 in Merge2_C\<close>

concept_instance gx: m0
  where carrier = "{12::nat}" (transparent)
  by -

concept_instance gy: m0
  where carrier = "{13::nat}" (transparent)
  by -

concept_instance gz: m1
  where carrier = "{14::nat}" (transparent)
  by -

text \<open>rd declared again (2.5): import_concept opens the new one, here and in the context of
  zr, and the sites of the old one stay open; of two notes of one rule that zj takes for one
  name, the later gives it\<close>

concept_instance (in m5) rd: m5
  where carrier = "A \<union> A" (transparent)
  for A :: "'a set"
  sorry

import_concept (in m5) rd

context zr begin import_concept rd end

lemma (in m5) r5a [concept_export]: "t5 (m5.carrier \<S>) = True"
  sorry

lemma (in m5) r5x [concept_export]: "{} \<union> m5.carrier \<S> = m5.carrier \<S>"
  sorry

concept_instance zj: m5
  where carrier = "{22::nat}" (transparent)
  by -

ML \<open>
fun open_sites base =
  Concept_Import.site_names \<^theory> |> filter (fn name =>
    hd (space_explode " " name) = base andalso Concept_Import.is_open \<^theory> name);
fun held_at site part =
  Concept_Import.copies_at \<^theory> site |> exists (fn {copy, ...} =>
    String.isSubstring part
      (XML.content_of (YXML.parse_body (Syntax.string_of_term \<^context> (Thm.prop_of copy)))));
\<close>

ML \<open>
local
  val [old, new] = open_sites "Merge2_Base.m5.rd";
  (*the fact by the first of the names that is one*)
  fun about names part =
    (case get_first (try (Proof_Context.get_thm \<^context>)) names of
      SOME th =>
        String.isSubstring part
          (XML.content_of (YXML.parse_body (Syntax.string_of_term \<^context> (Thm.prop_of th))))
    | NONE => false);
in
  val _ = \<^assert> (length (open_sites "Merge2_Base.zr|rd") = 2);
  val _ = \<^assert> (held_at old "t5 ?A" andalso held_at new "t5 (?A \<union> ?A)");
  val _ = \<^assert> (about ["Merge2_A.m5.rd.m5.r5x"] "?A \<union> ?A");
  val _ = \<^assert> (about ["zj.rd.r5", "zj.rd.m5.r5", "zj.m5.rd.m5.r5"] "?A \<union> ?A \<union> {}");
end
\<close>

end
