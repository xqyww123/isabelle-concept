(*test of fix I5 of the audit of concept_import.ML: the attributes that the package attaches,
  simp and extract_concepts, are its own, also where the user's theory declares homonyms
  (CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md, test 18; probe i5_attr_name.thy of
  concept_audit_zones_2026-12-26/confirm_import).  A theory of its own, as it shadows simp*)
theory Fix_I5_Test
  imports Concept.Concept
begin

ML \<open>
structure I5 =
struct
val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "fix_i5_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);
fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));
fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));
fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("fix_i5_test: " ^ commas (rev (! failures))));
fun shown ctxt th =
  Syntax.string_of_term (Config.put show_types false ctxt) (Thm.prop_of th)
  |> YXML.parse_body |> XML.content_of;
(*the homonym of extract_concepts has been applied*)
val applied = Synchronized.var "I5.applied" false;
end
\<close>

concept 'a mon5 = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes r_one5: "x \<in> carrier \<Longrightarrow> mult x one = x" and one_closed5: "one \<in> carrier"

attribute_setup extract_concepts =
  \<open>Scan.succeed (Thm.declaration_attribute (fn _ => fn context =>
    (Synchronized.change I5.applied (K true); context)))\<close>
  "a homonym"

lemma True
proof -
  fix G :: "int mon5"
  use_concept "mon5 G" sorry
  ML_val \<open>
    val _ = I5.check "I5: use_concept applies the package's extract_concepts, not the homonym"
      (not (Synchronized.value I5.applied));
  \<close>
  show True ..
qed

concept_instance zint5: "'b set mon5"
  where carrier = "Pow K" (transparent)  mult = "(\<union>)" (transparent)  one = "{}" (transparent)
  for K :: "'b set"
  sorry

attribute_setup simp = \<open>Scan.succeed (Thm.declaration_attribute (K I))\<close> "a homonym"

concept 'a mon52 = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes r_one52: "x \<in> carrier \<Longrightarrow> mult x one = x" and one_closed52: "one \<in> carrier"

concept_instance zint52: "'b set mon52"
  where carrier = "Pow K" (transparent)  mult = "(\<union>)" (transparent)  one = "{}" (transparent)
  for K :: "'b set"
  sorry

ML \<open>
local
  val thy = \<^theory>;
  val ctxt = \<^context>;
  fun sources C =
    Concept_Import.notes_of thy (Sign.intern_type thy C)
    |> maps #sources |> map (#1 o Token.name_of_src) |> distinct (op =);
  fun copies site =
    (case find_first (fn n => n = Sign.intern_const thy site) (Concept_Import.site_names thy) of
      SOME full => map (I5.shown ctxt o #copy) (Concept_Import.copies_at thy full)
    | NONE => []);
  val _ = I5.out ("  sources of the notes of mon5: " ^ commas (sources "mon5") ^ "; of mon52: " ^
    commas (sources "mon52"));
  val _ = I5.out ("  copies at zint5: " ^ commas (copies "zint5") ^ "; at zint52: " ^
    commas (copies "zint52"));
in
  val _ = I5.check "I5: the notes of mon52, after the homonym of simp, carry Pure.simp, as mon5's"
    (sources "mon52" = ["Pure.simp"] andalso sources "mon5" = ["Pure.simp"]);
  val _ = I5.check "I5: zint52 holds {} \<in> Pow ?K \<equiv> True, as zint5"
    (copies "zint52" = ["{} \<in> Pow ?K \<equiv> True"] andalso copies "zint5" = copies "zint52");
end
\<close>

ML \<open>I5.finish ()\<close>

end
