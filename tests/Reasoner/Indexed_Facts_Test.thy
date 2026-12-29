(*The field indexed_facts of Concept.template_rules (CONCEPT_TEMPLATE_RULES_RECORD_PLAN.md 2.1,
  4): the hook Proof_Context.Indexed_Facts holds the function of the template rules package
  alone, which calls concept's first; so, with auto_concept_extraction and auto_apply_templates
  on, a concept fact that a fact gives is known when the templates are applied to it, and the
  premise about it is not left on the instance.  With the option off, extract_concepts makes it
  known; a plain fact does not (item 11).  Each check is an assertion; what is checked goes to
  indexed_facts_test.out next to this theory*)
theory Indexed_Facts_Test
  imports Concept.Concept
begin

ML \<open>
structure IF =
struct

val out = Path.append (Resources.master_directory \<^theory>) (Path.basic "indexed_facts_test.out");
val _ = File.write out "";
fun note s = File.append out (s ^ "\n");
fun check name b = (note ((if b then "PASS " else "FAIL ") ^ name); \<^assert> b);

fun str ctxt t =
  Syntax.string_of_term (Config.put show_types false ctxt) t
  |> YXML.parse_body |> XML.content_of |> split_lines |> map Symbol.trim_blanks
  |> space_implode " ";

(*the instances that the walks of the package make, in their order*)
val made = Unsynchronized.ref ([]: (string * thm) list);
fun take () = rev (! made) before made := [];

(*the walks since the last take made one instance, which states the proposition s up to the
  names of schematic variables*)
fun one_instance ctxt name s =
  let
    val insts = take ();
    val expected = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s;
    val _ = List.app (fn (a, th) => note ("  made " ^ a ^ ": " ^ str ctxt (Thm.prop_of th))) insts;
    val thy = Proof_Context.theory_of ctxt;
  in
    check (name ^ ": " ^ s)
      (case insts of
        [(_, th)] =>
          Pattern.matches thy (Thm.prop_of th, expected) andalso
            Pattern.matches thy (expected, Thm.prop_of th)
      | _ => false)
  end;

end
\<close>

ML \<open>
  IF.check "the hook holds the function of the template rules package alone"
    (not (Proof_Context.Indexed_Facts.is_empty (Context.Theory \<^theory>)) andalso
      Proof_Context.Indexed_Facts.is_empty
        (Proof_Context.Indexed_Facts.remove (0, "Template_Rules.Template_Rules")
          (Context.Theory \<^theory>)))
\<close>

setup \<open>
  Context.theory_map
    (Template_Rules.observe_instances (fn insts => IF.made := rev insts @ ! IF.made))
\<close>

concept 'a mon = car :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  + assumes closed: "x \<in> car \<Longrightarrow> y \<in> car \<Longrightarrow> op x y \<in> car"

definition hom :: "'a mon \<Rightarrow> 'b set \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool"
  where "hom G K f \<longleftrightarrow> (\<forall>x\<in>mon.car G. f x \<in> K)"

lemma hom_into [template on "hom _ _ _"]: "mon S \<Longrightarrow> hom S K f \<Longrightarrow> x \<in> mon.car S \<Longrightarrow> f x \<in> K"
  by (simp add: hom_def)

text \<open>The order that the package relies on (run h1 O1, item 11 with the option on): concept's
  function on the indexed fact first, then the templates.  No extract_concepts is written.  Then
  item 11 with the option off: extract_concepts makes mon G known, a plain fact does not\<close>

notepad
begin
  fix G :: "'a mon" and K :: "'b set" and f :: "'a \<Rightarrow> 'b"
  ML_val \<open>ignore (IF.take ())\<close>
  note [[auto_apply_templates]]
  {
    note [[auto_concept_extraction]]
    assume c: "mon G \<and> hom G K f"
    ML_val \<open>
      IF.one_instance \<^context> "O1, 11 the option on: mon G \<and> hom G K f at hom_into, mon G removed"
        "?x \<in> mon.car G \<Longrightarrow> f ?x \<in> K"
    \<close>
  }
  {
    assume c [extract_concepts]: "mon G \<and> hom G K f"
    ML_val \<open>
      IF.one_instance \<^context> "11 the option off, extract_concepts: mon G removed"
        "?x \<in> mon.car G \<Longrightarrow> f ?x \<in> K"
    \<close>
  }
  {
    assume c: "mon G \<and> hom G K f"
    ML_val \<open>
      IF.one_instance \<^context> "11 the option off, plain: mon G stays"
        "mon G \<Longrightarrow> ?x \<in> mon.car G \<Longrightarrow> f ?x \<in> K"
    \<close>
  }
end

end
