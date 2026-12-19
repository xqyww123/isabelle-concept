(*the two sides merged: at the beginning of this theory the rule reaches the instance, the view,
  and through the view the instance of the other concept; the copies at the concept itself
  that both sides hold are held after the merge, so a deletion here reaches both*)
theory Merge_C
  imports Merge_A Merge_B
begin

ML \<open>
structure Merge =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "merge_test.out");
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
   if null (! failures) then () else error ("merge_test: " ^ commas (rev (! failures))));

end
\<close>

ML \<open>
local

val thy = \<^theory>;
val ctxt = \<^context>;
fun shown th = Merge.shown ctxt (Thm.prop_of th);
fun has name part =
  exists (String.isSubstring part o shown o #copy) (Concept_Import.copies_at thy name);
fun fact name part =
  (case try (Proof_Context.get_thms ctxt) name of
    SOME [th] => (Merge.out ("  " ^ name ^ ": " ^ shown th); String.isSubstring part (shown th))
  | _ => (Merge.out ("  " ^ name ^ ": no such fact"); false));

in

val _ =
  Concept_Import.site_names thy |> List.app (fn name =>
    (Merge.out ("site " ^ name);
     List.app (fn {copy, ...} => Merge.out ("  copy: " ^ shown copy))
      (Concept_Import.copies_at thy name)));
val _ = Merge.check "the instance of one side has the rule of the other"
  (has "Merge_B.mi" "max (max ?x ?x) ?x = ?x");
val _ = Merge.check "an opaque instance gets no name when the other theory marks the rule"
  (not (member (op =) (Concept_Import.site_names thy) \<^const_name>\<open>opaque\<close>) andalso
    not (can (Proof_Context.get_thms ctxt) "opaque.idem"));
val _ = Merge.check "the view of one side has the rule of the other"
  (has "Merge_B.two.p" "two.plus ?\<S> (two.plus ?\<S> ?x ?x) ?x = ?x");
val _ = Merge.check "through the view, the instance of the concept that has the view"
  (has "Merge_B.ti" "min (min ?x ?x) ?x = ?x");
val _ = Merge.check "the named copy at the instance" (fact "mi.idem" "max (max ?x ?x) ?x = ?x");
val _ = Merge.check "the named copy through the view"
  (fact "ti.two.p.mag.idem" "min (min ?x ?x) ?x = ?x");

end
\<close>

lemma "max (max (a::int) a) a = a"
  by (simp only: mi.idem UNIV_I)

ML_val \<open>
  val _ = Merge.check "after the merge: the copies at mgh itself of both sides are classical rules"
    (not (null (Merge.classical_rules \<^context> "mtag_a (mmh.MA")) andalso
      not (null (Merge.classical_rules \<^context> "mtag_b (mmh.MA")));
\<close>

declare (in mgh) ma [rule del]
declare (in mgh) mb [rule del]

ML_val \<open>
  val _ = Merge.check "a deletion after the merge reaches the copies at mgh itself of both sides"
    (null (Merge.classical_rules \<^context> "mtag_a (mmh.MA") andalso
      null (Merge.classical_rules \<^context> "mtag_b (mmh.MA"));
\<close>

ML_val \<open>Merge.finish ()\<close>

end
