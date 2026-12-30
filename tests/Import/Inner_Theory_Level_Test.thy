(*test of the attributes written inside concept_export on a statement at theory level (rule 10 and
  test 17 of ai-artifacts/CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md; concept B2, 2026-12-27).  It
  needs the patch of rule 10 in the Isabelle tree (rule10_generic_target.diff) and its subscriber
  (rule10_package_2.diff), with which it is registered in tests/ROOT*)
theory Inner_Theory_Level_Test
  imports Concept.Concept
begin

ML \<open>
structure T17 =
struct

val out_path =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "inner_theory_level_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);

fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

fun shown_term ctxt t =
  Syntax.unparse_term (Config.put show_types false ctxt)
    (singleton (Proof_Context.standard_term_uncheck ctxt) t)
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of;

fun shown ctxt th = shown_term ctxt (Thm.prop_of th);

fun has_const c th = Term.exists_Const (fn (c', _) => Long_Name.base_name c' = c) (Thm.prop_of th);

(*what a site holds of the rule with the constant c in it*)
fun entries ctxt name c =
  let val thy = Proof_Context.theory_of ctxt in
    (case
      find_first (fn full => Long_Name.base_name (hd (space_explode " " full)) = name)
        (Concept_Import.site_names thy)
     of
      SOME full => Concept_Import.copies_at thy full |> filter (has_const c o #copy)
    | NONE => [])
  end;

(*the theorem of a name*)
fun named ctxt name =
  (case try (Proof_Context.get_thms ctxt) name of
    SOME [th] => (out ("  " ^ name ^ ": " ^ shown ctxt th); SOME th)
  | _ => (out ("  " ^ name ^ ": no such fact"); NONE));

(*each rule that the simplifier makes of the theorem is a simp rule of the context, up to the
  names of schematic variables; the theorem transferred, as one that a theory has stored has
  only the name of its theory*)
fun is_simp ctxt th =
  let
    val thy = Proof_Context.theory_of ctxt;
    val simps = map (Thm.prop_of o #2) (Simplifier.dest_simps (Simplifier.simpset_of ctxt));
    val rules = Simplifier.mksimps ctxt (Thm.transfer thy th);
  in
    not (null rules) andalso
    forall (fn rule => exists (fn t => Pattern.equiv thy (t, Thm.prop_of rule)) simps) rules
  end;

(*how often each counting reader has read a text*)
val counts = Synchronized.var "T17.counts" (Symtab.empty: int Symtab.table);
fun count name = Synchronized.change counts (Symtab.map_default (name, 0) (fn n => n + 1));
fun counted name = the_default 0 (Symtab.lookup (Synchronized.value counts) name);

(*a term argument read by a reader that counts its readings of text*)
fun counting_term name =
  Scan.peek (fn context =>
    Args.named_term (fn s =>
      (count name; Syntax.read_term (Context.proof_of context) s)));

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then ()
   else error ("inner_theory_level_test: " ^ commas (rev (! failures))));

end
\<close>

concept 'a pm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

axiomatization g17 :: "'a \<Rightarrow> bool" and t17 t17b t17h :: "'a \<Rightarrow> bool" and g17a :: "'a \<Rightarrow> 'a"

lemma (in pm) mem: "pm.one \<S> \<in> pm.carrier \<S>"
  sorry

concept_instance zq: pm
  where carrier = "UNIV :: int set"  mult = "(+)" (transparent)  one = "0" (transparent)
  sorry

text \<open>the reading counters: count_in written inside the mark, count_beside beside it, neither
  with a handler; count_h beside it, with a handler that declares at sites\<close>

attribute_setup count_in =
  \<open>T17.counting_term "in" >> K (Thm.declaration_attribute (K I))\<close>
  "reading a term, counted"

attribute_setup count_beside =
  \<open>T17.counting_term "beside" >> K (Thm.declaration_attribute (K I))\<close>
  "reading a term, counted"

attribute_setup count_h =
  \<open>T17.counting_term "h" >> K (Thm.declaration_attribute (K I))\<close>
  "reading a term, counted, with a handler"

setup \<open>
  Context.theory_map
    (Concept_Import.add_handler "count_h"
      {needed = K (K true), declare = Concept_Import.apply_attribute, gathered = false,
       part = K (K []), rules = K (K []), matches_own_premise = K (K false),
       known_by = fn _ => fn th => [Thm.full_prop_of th],
       tools = ["count_h"],
       at_own = Concept_Import.Nothing, at_sites = true, deletion_where_added = false,
       pruned_on_hold = false})
\<close>


section \<open>A fact of the concept in the list: the copy at the site\<close>

lemma foo [concept_export [OF pm.mem, simp]]: "pm G \<Longrightarrow> pm.one G \<in> pm.carrier G \<Longrightarrow> g17 (pm.one G)"
  sorry

lemma (in pm) foo_in [concept_export [OF mem, simp]]:
  "pm.one \<S> \<in> pm.carrier \<S> \<Longrightarrow> t17h (pm.one \<S>)"
  sorry

ML \<open>
val ctxt = \<^context>;
(*the theorem of the name, as shown, and a simp rule*)
fun simp_named label ctxt name text =
  T17.check label
    (case T17.named ctxt name of
      SOME th => T17.shown ctxt th = text andalso T17.is_simp ctxt th
    | NONE => false);
val _ = simp_named "17. zq.foo is foo's copy with the copy of pm.mem at zq, a simp rule" ctxt
  "zq.foo" "g17 0";
val _ = simp_named "17. zq.foo_in, of a block: the copy with the copy of mem at zq, a simp rule"
  ctxt "zq.foo_in" "t17h 0";
\<close>


section \<open>A later command at theory level (rule 3)\<close>

lemma a [concept_export [symmetric]]: "pm G \<Longrightarrow> pm.mult G x (pm.one G) = g17a x"
  sorry

declare a [concept_export [symmetric, simp]]

ML \<open>
(*at a site: the simp rule is the reversed copy, which is no simp rule; its name the reversed copy
  still; one entry*)
fun later label ctxt site =
  T17.check ("17. " ^ label ^ ": the later [symmetric, simp] makes the reversed copy a simp rule")
    (case (T17.entries ctxt site "g17a", T17.named ctxt (site ^ ".a")) of
      ([{copy, ...}], SOME th) =>
        let val reversed = copy RS @{thm sym} in
          T17.out ("  the copy at " ^ site ^ ": " ^ T17.shown ctxt copy);
          T17.is_simp ctxt reversed andalso not (T17.is_simp ctxt copy) andalso
            Pattern.equiv (Proof_Context.theory_of ctxt) (Thm.prop_of th, Thm.prop_of reversed)
        end
    | (es, _) => (T17.out ("  entries: " ^ string_of_int (length es)); false));
val _ = later "zq" \<^context> "zq";
\<close>


section \<open>No reading by the import\<close>

lemma bar [count_beside "x", concept_export [count_in "x"]]: "pm G \<Longrightarrow> t17 (pm.one G)"
  sorry

ML \<open>
val _ = T17.out ("  readings: inside " ^ string_of_int (T17.counted "in") ^ ", beside " ^
  string_of_int (T17.counted "beside"));
val _ = T17.check "17. the reader inside the mark reads as often as the one beside: 3 times"
  (T17.counted "in" = T17.counted "beside" andalso T17.counted "in" = 3);
val in_before_zn = T17.counted "in";
\<close>

text \<open>count_h beside the mark: the note's source holds no value; its term is read at each copy\<close>

lemma baz [count_h "x", concept_export]: "pm G \<Longrightarrow> t17b (pm.one G)"
  sorry

ML \<open>
val thy = \<^theory>;
val h_note =
  Concept_Import.notes_of thy (Sign.intern_type thy "pm")
  |> filter (fn {rule, ...} => T17.has_const "t17b" rule);
fun values_of src = map_filter Token.get_value (Token.args_of_src src);
val _ = T17.check "17. count_h beside: its source in the note holds no value"
  (case h_note of
    [{sources, ...}] =>
      exists (fn src => Long_Name.base_name (#1 (Token.name_of_src src)) = "count_h") sources
      andalso
      forall (null o values_of) sources
  | _ => false);
val h_before_zn = T17.counted "h";
\<close>

concept_instance zn: pm
  where carrier = "UNIV :: nat set"  mult = "(*)" (transparent)  one = "1" (transparent)
  sorry

ML \<open>
val _ = T17.out ("  readings after zn: inside " ^ string_of_int (T17.counted "in") ^ ", count_h " ^
  string_of_int (T17.counted "h") ^ " (before " ^ string_of_int h_before_zn ^ ")");
val _ = T17.check "17. zn's declaration reads nothing of the list inside"
  (T17.counted "in" = in_before_zn);
val _ = T17.check "17. count_h beside is read again at zn's copy" (T17.counted "h" > h_before_zn);
val ctxt = \<^context>;
val _ = simp_named "17. zn.foo is as zq.foo" ctxt "zn.foo" "g17 1";
val _ = simp_named "17. zn.foo_in is as zq.foo_in" ctxt "zn.foo_in" "t17h 1";
val _ = later "zn" ctxt "zn";
\<close>

ML \<open>T17.finish ()\<close>

end
