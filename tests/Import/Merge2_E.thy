(*the two merges merged: the rule that the second has added comes through the view and part*)
theory Merge2_E
  imports Merge2_C Merge2_D
begin

concept_instance we: w
  where carrier = "{7::nat}" (transparent)
  by -

ML \<open>
local

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "merge2e_test.out");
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
val _ = check "the rule of the second merge comes through the view and part"
  (at_part "\<or> ?x = ?x \<or> ?x = ?x" |> exists (fn {id, ...} =>
    (case id of
      Concept_Import.Made (n1, Concept_Import.Made (n2, Concept_Import.Own _)) =>
        ends "w.v" n1 andalso ends "m0.part" n2
    | _ => false)));
val _ = check "a site declared after it has that rule"
  (one_name "we" ["concept (m0.part (w.v we) ?A)", "\<or> ?x = ?x \<or> ?x = ?x"] ".w.v.m0.part.");
val _ = check "a site of the first merge has that rule"
  (one_name "wn2" ["concept (m0.part (w.v wn2) ?A)", "\<or> ?x = ?x \<or> ?x = ?x"] ".w.v.m0.part.");
val _ = out ("failures: " ^ string_of_int (length (! failures)));
val _ = if null (! failures) then () else error ("merge2e_test: " ^ commas (rev (! failures)));

end
\<close>

text \<open>the lookup chain of a block has the prefixes of the theories whose copies by a name are
  under it, also of one that has opened no block of it: Merge2_C has the rule r_b, but no block
  of the instance mb, of w, of m0.part or of m0.part_b, which another theory than that of m0
  declares, nor of mp, a site with a parameter (7.4)\<close>

ML \<open>fun meant ctxt name = #1 (Thm.get_name_hint (Proof_Context.get_thm ctxt name))\<close>

context mb begin
ML \<open>\<^assert> (meant \<^context> "r_b" = "Merge2_C.mb.m0.r_b")\<close>
end

context w begin
ML \<open>\<^assert> (meant \<^context> "v.r_b" = "Merge2_C.w.v.m0.r_b")\<close>
end

context m0.part begin
ML \<open>\<^assert> (meant \<^context> "r_b" = "Merge2_C.m0.part.m0.r_b")\<close>
end

context m0.part_b begin
ML \<open>\<^assert> (meant \<^context> "r_b" = "Merge2_C.m0.part_b.m0.r_b")\<close>
end

context mp begin
ML \<open>\<^assert> (meant \<^context> "part.r_b" = "Merge2_C.mp.m0.part.m0.r_b")\<close>
end

text \<open>what a block has stored under a path of the theory comes before the copies of that
  theory, which are bound without the path\<close>

context alg.ab begin
ML \<open>\<^assert> (meant \<^context> "r_b" = "Merge2_C.alg.ab.r_b")\<close>
end

text \<open>two instances by one name (7.4): a name that both would bind is the newer one's, and the
  other keeps its copy without a name; in the same command, a name that one alone binds is its
  own; the name that went to the newer one does not make the other's segment of the concept
  optional\<close>

lemma (in m1) bar [concept_export]:
  "x \<in> m0.carrier \<S> \<Longrightarrow> x \<in> m0.carrier \<S> \<or> False"
  sorry

lemma (in m0) foo [simp, concept_export]: "m0.carrier \<S> \<union> {} = m0.carrier \<S>"
  sorry

lemmas q [concept_export] = m0.foo m1.bar

lemma (in m1) foo [concept_export]: "{} \<union> m0.carrier \<S> = m0.carrier \<S>"
  sorry

ML \<open>
local
  fun statement name =
    Syntax.string_of_term \<^context> (Thm.prop_of (Proof_Context.get_thm \<^context> name))
    |> YXML.parse_body |> XML.content_of;
  fun about name part = String.isSubstring part (statement name);
  fun held site part =
    Concept_Import.copies_at \<^theory> site |> exists (fn {copy, ...} =>
      String.isSubstring part
        (XML.content_of (YXML.parse_body
          (Syntax.string_of_term \<^context> (Thm.prop_of copy)))));
  fun named rule fact = is_some (Concept_Import.name_of_copy \<^theory> rule fact);
in
  val _ = \<^assert> (about "Merge2_C.gx.m0.r_b" "{12}");
  val _ = \<^assert> (about "Merge2_C.gy.m0.r_b" "{13}" orelse about "Merge2_C.gy.m0.r_b" "{15}");
  val _ = \<^assert> (about "Merge2_D.gy.m0.r_d" "{13}" orelse about "Merge2_D.gy.m0.r_d" "{15}");
  val _ = \<^assert> (about "Merge2_E.gz.m1.bar" "{14}");
  val _ = \<^assert> (about "Merge2_E.gz.m0.foo" "{16}");
  val _ = \<^assert> (held "Merge2_A.gz" "{14} \<union> {} = {14}");
  val _ = \<^assert> (about "Merge2_E.gz.m1.q" "{14}" andalso about "Merge2_E.gz.m0.q" "{16}");
  val _ = \<^assert> (about "Merge2_E.gz.m1.foo" "{14}" andalso about "gz.foo" "{16}");
  (*the older gz has lost the name of m0.foo alone*)
  val _ = \<^assert>
    (named @{thm m0.foo} \<^prop>\<open>m0 Merge2_C.gz\<close> andalso
      not (named @{thm m0.foo} \<^prop>\<open>m0 Merge2_A.gz\<close>) andalso
      named @{thm m1.foo} \<^prop>\<open>m1 Merge2_A.gz\<close>);
  (*a rule that is not marked, named before the merges*)
  val _ = \<^assert>
    (about "Merge2_A.gz.m0.r_s" "{14}" andalso
      named @{thm m0.r_s} \<^prop>\<open>m0 Merge2_A.gz\<close> andalso
      named @{thm m0.r_s} \<^prop>\<open>m0 Merge2_C.gz\<close>);
end
\<close>

text \<open>a later declaration of a rule whose copies an earlier theory has named: the names stay\<close>

declare (in m0) r_b [intro]

ML \<open>
val _ = \<^assert>
  (#1 (Thm.get_name_hint (Proof_Context.get_thm \<^context> "gx.m0.r_b")) = "Merge2_C.gx.m0.r_b");
\<close>

end
