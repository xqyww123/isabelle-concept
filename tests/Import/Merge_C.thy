(*the two sides merged: at the beginning of this theory the rule reaches the instance, the view,
  and through the view the instance of the other concept*)
theory Merge_C
  imports Merge_A Merge_B
begin

ML \<open>
local

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "merge_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);
fun out s =
  (Unsynchronized.change lines (cons s); File.write out_path (cat_lines (rev (! lines)) ^ "\n"));
val thy = \<^theory>;
val ctxt = \<^context>;
fun shown th =
  XML.content_of (YXML.parse_body
    (Syntax.string_of_term (Config.put show_types false ctxt) (Thm.prop_of th)));
fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));
fun has name part =
  exists (String.isSubstring part o shown o #copy) (Concept_Import.copies_at thy name);
fun fact name part =
  (case try (Proof_Context.get_thms ctxt) name of
    SOME [th] => (out ("  " ^ name ^ ": " ^ shown th); String.isSubstring part (shown th))
  | _ => (out ("  " ^ name ^ ": no such fact"); false));

in

val _ =
  Concept_Import.site_names thy |> List.app (fn name =>
    (out ("site " ^ name);
     List.app (fn {copy, ...} => out ("  copy: " ^ shown copy)) (Concept_Import.copies_at thy name)));
val _ = check "the instance of one side has the rule of the other"
  (has "Merge_B.mi" "max (max ?x ?x) ?x = ?x");
val _ = check "the view of one side has the rule of the other"
  (has "Merge_B.two.p" "two.plus ?\<S> (two.plus ?\<S> ?x ?x) ?x = ?x");
val _ = check "through the view, the instance of the concept that has the view"
  (has "Merge_B.ti" "min (min ?x ?x) ?x = ?x");
val _ = check "the named copy at the instance" (fact "mi.idem" "max (max ?x ?x) ?x = ?x");
val _ = check "the named copy through the view"
  (fact "ti.two.p.mag.idem" "min (min ?x ?x) ?x = ?x");
val _ = out ("failures: " ^ string_of_int (length (! failures)));
val _ = if null (! failures) then () else error ("merge_test: " ^ commas (rev (! failures)));

end
\<close>

lemma "max (max (a::int) a) a = a"
  by (simp only: mi.idem UNIV_I)

end
