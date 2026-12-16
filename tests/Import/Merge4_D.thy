(*the two sides merged, the context of zm4 first: the group on m4x.kp4 zm4 ?H has the way of the
  theory that comes first, the context's; what each side has declared stays; a rule that comes
  later reaches that group once, by that way*)
theory Merge4_D
  imports Merge4_B Merge4_A
begin

lemma (in m4x) k_two [simp, concept_export]: "tag_k2 (m4x.carrier \<S>) = True"
  sorry

ML \<open>
local

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "merge4d_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);
fun out s =
  (Unsynchronized.change lines (cons s); File.write out_path (cat_lines (rev (! lines)) ^ "\n"));
fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

val thy = \<^theory>;
val ctxt = \<^context>;
(*printed with the uncheck phase of Isabelle alone, which contracts abbreviations, so that the
  notation of a library does not change what a check reads*)
fun shown th =
  Syntax.unparse_term (Config.put show_types false ctxt)
    (singleton (Proof_Context.standard_term_uncheck ctxt) (Thm.prop_of th))
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of;
fun copies name =
  let val cs = map (shown o #copy) (Concept_Import.copies_at thy name)
  in out ("  copies at " ^ name ^ ":"); List.app (fn c => out ("    " ^ c)) cs; cs end;
fun on_kp4 tag cs = filter (fn c => String.isSubstring tag c andalso String.isSubstring "kp4" c) cs;

val zm4 = Sign.intern_const thy "zm4";
val at_zm4 = copies zm4;
val at_context =
  copies (the (find_first (fn name => hd (space_explode " " name) = zm4 ^ "|kp4")
    (Concept_Import.site_names thy)));

in

val _ = check "both sides' copies of k_one on kp4 stay"
  (length (on_kp4 "tag_k1" at_zm4) = 1 andalso length (on_kp4 "tag_k1" at_context) = 1);
val _ = check "the later rule reaches the group once, by the way of the first theory (the context)"
  (null (on_kp4 "tag_k2" at_zm4) andalso length (on_kp4 "tag_k2" at_context) = 1);
val _ = out ("failures: " ^ string_of_int (length (! failures)));
val _ = if null (! failures) then () else error ("merge4d_test: " ^ commas (rev (! failures)));

end
\<close>

end
