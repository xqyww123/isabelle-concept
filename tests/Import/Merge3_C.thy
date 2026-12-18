(*the two sides merged, the side without a rule first: its way stays; a site declared after
  the merge and use_concept get the later rules by it (marked rules, so that every reader
  declares its copy); a marked rule keeps its name when an unrelated fact has the same name*)
theory Merge3_C
  imports Merge3_B Merge3_A
begin

concept_instance wn: w3
  where carrier = "{6::nat}" (transparent)
  by -

lemma (in m3) r2 [intro, concept_export]: "x \<in> m3.carrier \<S> \<Longrightarrow> t3 (m3.carrier \<S>) (id x)"
  sorry

concept_instance wp: w3
  where carrier = "{n}" (transparent)
  for n :: nat
  by -

text \<open>unrelated facts by the names of the marked facts, one of them a fact of two theorems;
  a site declared afterwards\<close>

local_setup \<open>
  Local_Theory.note ((Binding.qualify true "m3" \<^binding>\<open>l_one\<close>, []), @{thms TrueI}) #> #2
  #> Local_Theory.note ((Binding.qualify true "m3" \<^binding>\<open>l_two\<close>, []), @{thms TrueI}) #> #2
\<close>

concept_instance mg: m3
  where carrier = "{7::nat}" (transparent)
  by -

ML \<open>
structure Merge3 =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "merge3_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);
fun out s =
  (Unsynchronized.change lines (cons s); File.write out_path (cat_lines (rev (! lines)) ^ "\n"));
(*printed with the uncheck phase of Isabelle alone, which contracts abbreviations, so that the
  notation of a library does not change what a check reads*)
fun shown ctxt t =
  Syntax.unparse_term (Config.put show_types false ctxt)
    (singleton (Proof_Context.standard_term_uncheck ctxt) t)
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of;
fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));
fun classical_rules ctxt part =
  let
    val found =
      Classical.dest_decls ctxt (K true)
      |> map (shown ctxt o Term_Subst.zero_var_indexes o Thm.prop_of o #1)
      |> filter (String.isSubstring part);
    val _ = out ("  classical rules with " ^ part ^ ": " ^ commas found);
  in found end;
fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("merge3_test: " ^ commas (rev (! failures))));

end
\<close>

ML \<open>
val thy = \<^theory>;
val _ =
  Concept_Import.notes_of thy (Sign.intern_const thy "w3") |> List.app (fn {rule, ...} =>
    Merge3.out ("  note of w3: " ^ Merge3.shown \<^context> (Thm.prop_of rule)));
val _ = Merge3.check "a site declared after the merge: the rule from before it"
  (length (Merge3.classical_rules \<^context> "concept (m3.part (w3.v wn) ?A); ?x \<in> ?A\<rbrakk> \<Longrightarrow> t3 ?A ?x") = 1);
val _ = Merge3.check "a site declared after the merge: the rule after it"
  (length (Merge3.classical_rules \<^context> "concept (m3.part (w3.v wn) ?A); ?x \<in> ?A\<rbrakk> \<Longrightarrow> t3 ?A (id ?x)") = 1);
val _ = Merge3.check "a lone marked rule keeps its name when an unrelated fact has it"
  (can (Proof_Context.get_thms \<^context>) "mg.l_one");
val _ = Merge3.check "a lone marked fact of two theorems keeps its name for both"
  (case try (Proof_Context.get_thms \<^context>) "mg.l_two" of SOME [_, _] => true | _ => false);
\<close>

lemma True
proof -
  use_concept K: "w3 (wp 3)" by concept_fact
  ML_val \<open>
    val _ = Merge3.check "use_concept after the merge: the rule after it"
      (length (Merge3.classical_rules \<^context> "concept (m3.part (w3.v (wp 3)) ?A); ?x \<in> ?A\<rbrakk> \<Longrightarrow> t3 ?A (id ?x)") = 1);
    val _ = Merge3.finish ();
  \<close>
  show ?thesis ..
qed

end
