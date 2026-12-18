(*test of the exclusion of a part given by a term, P = t (5.3 of CONCEPT_E_IMPORT_PLAN.md,
  "how the two exclusions are judged"; concept E, 2026-12-07).  Every rule is marked, so that
  a named copy shows where its note is imported*)
theory Exclusion_Test
  imports Concept.Concept
begin

ML \<open>
structure XTest =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "exclusion_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);

fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

(*the names of the facts of the theory below a prefix, the short ones*)
fun named thy prefix =
  let
    val full = Sign.full_name thy (Binding.qualified_name prefix);
    val names =
      Facts.dest_static false [] (Global_Theory.facts_of thy)
      |> map #1 |> filter (String.isPrefix (full ^ "."))
      |> map (unprefix (full ^ ".")) |> sort_strings;
    val _ = out ("  names below " ^ prefix ^ ": " ^ commas names);
  in names end;

(*the proposition of a theorem, printed with the uncheck phase of Isabelle alone, which contracts
  abbreviations, so that the notation of a library does not change what a check reads*)
fun shown ctxt th =
  Syntax.unparse_term ctxt
    (singleton (Proof_Context.standard_term_uncheck ctxt) (Thm.prop_of th))
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of;

fun has_rule names rule = exists (String.isSuffix ("." ^ rule)) names orelse member (op =) names rule;

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("exclusion_test: " ^ commas (rev (! failures))));

end
\<close>

consts tag_m :: "'a \<Rightarrow> bool"
consts tag_r :: "'a \<Rightarrow> bool"
consts tag_c :: "bool \<Rightarrow> bool"
consts tag_r2 :: "'a \<Rightarrow> bool"
consts qc8 :: "bool \<Rightarrow> bool"

concept 'a m8 = carrier :: "'a set" + one :: 'a
concept 'a r8 = "'a m8" + zero :: 'a + rv: "'a m8" where carrier = carrier
concept 'a c8 = "'a r8" + flag :: bool

lemma (in m8) m_rule [simp, concept_export]: "tag_m (m8.one \<S>) = True"
  sorry
lemma (in r8) r_rule [simp, concept_export]: "tag_r (r8.zero \<S>) = True"
  sorry
lemma (in c8) c_rule [simp, concept_export]: "tag_c (c8.flag \<S>) = True"
  sorry

text \<open>an instance in r8, opened in its block: its notes are notes of r8\<close>

concept_instance (in r8) rs: r8
  where carrier = H (transparent)  one = "m8.one (r8.m8 \<S>)" (transparent)  zero = "r8.zero \<S>" (transparent)  rv.one = "m8.one (r8.rv \<S>)" (transparent)
  if h: "r8.zero \<S> \<in> H"
  for H :: "'a set"
  sorry

import_concept (in r8) rs

text \<open>another instance in r8, which the block of r8 does not open\<close>

concept_instance (in r8) rs2: r8
  where carrier = H (transparent)  one = "m8.one (r8.m8 \<S>)" (transparent)  zero = "r8.zero \<S>" (transparent)  rv.one = "m8.one (r8.rv \<S>)" (transparent)
  if h: "r8.zero \<S> \<in> H"
  for H :: "'a set"
  sorry

text \<open>three sources of the ring node: without parameters and conditions; with a parameter,
  not opened; with a condition, opened at its declaration with copies under its premise\<close>

concept_instance zm8: m8 where carrier = "UNIV :: int set" (transparent)  one = "1" (transparent) by -
concept_instance zr8: r8 where m8 = zm8 (transparent)  zero = "0" (transparent)  rv.one = "1" (transparent) by -
concept_instance pr8: r8 where m8 = zm8 (transparent)  zero = "n" (transparent)  rv.one = "1" (transparent) for n :: int by -
concept_instance qr8: r8 where m8 = zm8 (transparent)  zero = "0" (transparent)  rv.one = "1" (transparent) if q: "qc8 True" sorry

text \<open>the instances of c8 on them\<close>

concept_instance cA: c8 where r8 = zr8 (transparent)  flag = "True" (transparent) by -
concept_instance cB: c8 where r8 = "pr8 3" (transparent)  flag = "True" (transparent) by -
concept_instance cC: c8 where r8 = qr8 (transparent)  flag = "True" (transparent) sorry

ML_val \<open>
  val thy = \<^theory>;
  val a = XTest.named thy "cA" and b = XTest.named thy "cB" and c = XTest.named thy "cC";
  val _ = XTest.named thy "zr8";
  val _ = XTest.check "cA, r8 = zr8 without parameters and conditions: the notes of r8 and m8 are not imported"
    (XTest.has_rule a "c_rule" andalso not (XTest.has_rule a "r_rule") andalso
      not (XTest.has_rule a "m_rule"));
  val _ = XTest.check "cB, r8 = pr8 3 with a parameter: every note is imported"
    (XTest.has_rule b "c_rule" andalso XTest.has_rule b "r_rule" andalso XTest.has_rule b "m_rule");
  val _ = XTest.check "cC, r8 = qr8 with a condition: every note is imported"
    (XTest.has_rule c "c_rule" andalso XTest.has_rule c "r_rule" andalso XTest.has_rule c "m_rule");
\<close>

text \<open>a rule that comes later is kept the same way\<close>

lemma (in r8) r_rule2 [simp, concept_export]: "tag_r2 (r8.zero \<S>) = True"
  sorry

ML_val \<open>
  val thy = \<^theory>;
  val _ = XTest.check "a later rule of r8: not at cA, at cB and cC, at zr8"
    (not (XTest.has_rule (XTest.named thy "cA") "r_rule2") andalso
      XTest.has_rule (XTest.named thy "cB") "r_rule2" andalso
      XTest.has_rule (XTest.named thy "cC") "r_rule2" andalso
      XTest.has_rule (XTest.named thy "zr8") "r_rule2");
\<close>

text \<open>use_concept on an instance with a parameter whose ring node is zr8: the same judgement\<close>

concept_instance cP: c8 where r8 = zr8 (transparent)  flag = "b" (transparent) for b :: bool by -

lemma True
proof -
  use_concept K: "c8 (cP True)" by concept_fact
  ML_val \<open>
    fun bound name = can (Proof_Context.get_thms \<^context>) name;
    val found = filter bound ["K.c8.c_rule", "K.r8.r_rule", "K.m8.m_rule"];
    val _ = XTest.out ("  names below K: " ^ commas found);
    val _ = XTest.check "use_concept at cP True, r8 = zr8: the notes of r8 and m8 are not imported"
      (found = ["K.c8.c_rule"]);
  \<close>
  show ?thesis ..
qed

text \<open>a view whose header gives a node as a whole by a term whose hidden field is True, so that
  the view has a node equation: the m8 node of the view zz of d9 is zm8.  At the view site the
  notes on that node are not made, those of cm9 itself are\<close>

consts tag_cm :: "bool \<Rightarrow> bool"

concept 'a cm9 = "'a m8" + cflag :: bool
lemma (in cm9) cm_rule [simp, concept_export]: "tag_cm (cm9.cflag \<S>) = True"
  sorry

concept 'a d9 = "'a r8" + zz: "int cm9" where m8 = zm8

ML_val \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val d9 = Sign.intern_const thy "d9";
  val nodes = Concept_Type.provided_nodes thy (Sign.intern_const thy "d9.zz");
  val _ = XTest.out ("  nodes of d9.zz: " ^
    commas (map (fn {views, concept} => space_implode "." views ^ " of " ^ concept) nodes));
  val made =
    Concept_Import.notes_of thy d9 |> filter (is_some o #origin)
    |> map (fn {rule, ...} => XTest.shown ctxt rule);
  val _ = List.app (fn s => XTest.out ("  note of d9 made at a view: " ^ s)) made;
  val _ = XTest.check "the view zz of d9: the note of cm9 is made, that of m8 on the node is not"
    (not (null nodes) andalso exists (String.isSubstring "tag_cm") made andalso
      not (exists (String.isSubstring "tag_m ") made));
\<close>

text \<open>the notes of r8 that its view rv and its instance rs make come to zr8 and not to cA (2026-12-07,
  review BC7); then the block of c8 opens rs2, an instance of r8 that the block of r8 has not
  opened, through the node: those notes are notes of c8, which zr8 does not read, so cA takes
  them\<close>

ML_val \<open>
  val thy = \<^theory>;
  fun shown_copies name =
    map (fn {copy, ...} => XTest.shown \<^context> copy)
      (Concept_Import.copies_at thy (Sign.intern_const thy name));
  val at_cA = shown_copies "cA" and at_zr8 = shown_copies "zr8";
  val _ = List.app (fn c => XTest.out ("  copy at cA: " ^ c)) at_cA;
  val _ = XTest.check "the notes of r8 made at rs: at zr8, not at cA"
    (exists (String.isSubstring "r8.rs zr8") at_zr8 andalso
      not (exists (String.isSubstring "r8.rs") at_cA));
  val names_zr8 = XTest.named thy "zr8" and names_cA = XTest.named thy "cA";
  val _ = XTest.check "the notes of r8 made at its view rv: at zr8, not at cA"
    (exists (String.isPrefix "r8.rv.") names_zr8 andalso
      not (exists (String.isSubstring "rv") names_cA));
\<close>

import_concept (in c8) rs2

ML_val \<open>
  val thy = \<^theory>;
  val at_cA =
    map (fn {copy, ...} => XTest.shown \<^context> copy)
      (Concept_Import.copies_at thy (Sign.intern_const thy "cA"));
  val _ = List.app (fn c => XTest.out ("  copy at cA: " ^ c)) at_cA;
  val _ = XTest.check "the block of c8 opens rs2 through the node: cA takes those notes"
    (exists (String.isSubstring "r8.rs2") at_cA andalso
      not (exists (String.isSubstring "rs2") (XTest.named thy "zr8")));
\<close>

text \<open>a node whose path passes through a view with a qualifier: the view x of vq has the node of
  its view rv given as zm8; at the view site the notes that r8 has from rv are not made, the
  other notes of r8 are\<close>

concept 'a vq = carrier :: "'a set" + x: "int r8" where one = "1"  zero = "0"  rv = zm8

ML_val \<open>
  val thy = \<^theory>;
  val nodes = Concept_Type.provided_nodes thy (Sign.intern_const thy "vq.x");
  val _ = XTest.out ("  nodes of vq.x: " ^
    commas (map (fn {views, concept} => space_implode "." views ^ " of " ^ concept) nodes));
  val notes = Concept_Import.notes_of thy (Sign.intern_const thy "vq");
  fun through_rv (Concept_Import.Made (_, Concept_Import.Made (s, _))) = String.isSuffix "r8.rv" s
    | through_rv _ = false;
  fun from_x (Concept_Import.Made (s, _)) = String.isSuffix "vq.x" s
    | from_x _ = false;
  val _ = XTest.check "the view x of vq: none of the notes of r8 from rv, the other notes of r8"
    (not (null nodes) andalso not (exists (through_rv o #id) notes) andalso
      exists (from_x o #id) notes);
\<close>

text \<open>a node whose path passes through a view with a qualifier and then further down (review of
  2026-12-07, AD4): the view y of e9 has the node of cv.m8 given as zm8, where cv is a view of
  k9 on cm9 and m8 is the major parent of cm9.  The site of cv makes notes of k9 from the
  tables of cm9 and of m8; at the view y the notes from m8 are not made, the note from cm9 is\<close>

concept 'a k9 = carrier :: "'a set" + cv: "'a cm9" where carrier = carrier
concept 'a e9 = carrier :: "'a set" + y: "int k9" where cv.m8 = zm8

ML_val \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val nodes = Concept_Type.provided_nodes thy (Sign.intern_const thy "e9.y");
  val _ = XTest.out ("  nodes of e9.y: " ^
    commas (map (fn {views, concept} => space_implode "." views ^ " of " ^ concept) nodes));
  fun shown ({rule, ...}: Concept_Import.note) = XTest.shown ctxt rule;
  fun through_cv (Concept_Import.Made (_, Concept_Import.Made (s, _))) = String.isSuffix "k9.cv" s
    | through_cv _ = false;
  val from_cv =
    Concept_Import.notes_of thy (Sign.intern_const thy "e9") |> filter (through_cv o #id)
    |> map shown;
  val _ = List.app (fn s => XTest.out ("  note of e9 made at y from a note made at cv: " ^ s)) from_cv;
  val _ = XTest.check "the view y of e9: from the notes made at cv, that of cm9, not those of m8"
    (not (null nodes) andalso exists (String.isSubstring "tag_cm") from_cv andalso
      not (exists (String.isSubstring "tag_m ") from_cv));
\<close>

text \<open>a node that the closure of the node equations supplies: gh8 gives the node m8 of its view GA
  by MA; dd8 gives the node GA of its view h by its view G.  The rule of g8 gives gh8 a note made
  at GA, which is not made at h.  The closure supplies the node h.mh8.MA (MA of the major parent
  of gh8), on which the notes of m8 are not made either; the notes that the view MB, no node, makes
  are\<close>

consts tag_g8 :: "'a \<Rightarrow> bool"

concept 'a g8 = "'a m8" + inv8 :: "'a \<Rightarrow> 'a"
concept ('a, 'b) mh8 = MA: "'a m8" + MB: "'b m8" + f8 :: "'a \<Rightarrow> 'b"
concept ('a, 'b) gh8 = "('a, 'b) mh8" + GA: "'a g8" where m8 = MA
concept ('a, 'b) dd8 = G: "'a g8" + h: "('a, 'b) gh8" where GA = G

lemma (in g8) g_rule [simp, concept_export]: "tag_g8 (g8.inv8 \<S>) = True"
  sorry

ML_val \<open>
  val thy = \<^theory>;
  val nodes = Concept_Type.provided_nodes thy (Sign.intern_const thy "dd8.h");
  val _ = XTest.out ("  nodes of dd8.h: " ^
    commas (map (fn {views, concept} => space_implode "." views ^ " of " ^ concept) nodes));
  val notes = Concept_Import.notes_of thy (Sign.intern_const thy "dd8");
  fun made_at suffix (Concept_Import.Made (s, id)) = String.isSuffix suffix s orelse made_at suffix id
    | made_at _ _ = false;
  fun at_h ({id, ...}: Concept_Import.note) =
    (case id of Concept_Import.Made (s, _) => String.isSuffix "dd8.h" s | _ => false);
  fun at_g ({id, ...}: Concept_Import.note) =
    (case id of Concept_Import.Made (s, _) => String.isSuffix "dd8.G" s | _ => false);
  fun shown ({rule, ...}: Concept_Import.note) = XTest.shown \<^context> rule;
  val made_at_g = map shown (filter at_g notes);
  val _ = List.app (fn s => XTest.out ("  note of dd8 made at G: " ^ s)) made_at_g;
  val _ = XTest.check "dd8.h: the supplied node h.mh8.MA is among its nodes"
    (exists (fn {views, ...} => exists (String.isSuffix "mh8.MA") views) nodes);
  val _ = XTest.check "dd8.h: no notes that came through the written node GA, where gh8 has one"
    (exists (made_at "gh8.GA" o #id) (Concept_Import.notes_of thy (Sign.intern_const thy "gh8"))
      andalso not (exists (fn r => at_h r andalso made_at "gh8.GA" (#id r)) notes));
  val _ = XTest.check "dd8.h: no notes that came through the supplied node mh8.MA"
    (not (exists (fn r => at_h r andalso made_at "mh8.MA" (#id r)) notes));
  val _ = XTest.check "dd8.h: the notes that came through the view MB, no node, are made"
    (exists (fn r => at_h r andalso made_at "mh8.MB" (#id r)) notes);
  val _ = XTest.check "dd8.G: the notes of g8 and m8 are made there"
    (exists (String.isSubstring "tag_g8") made_at_g andalso
      exists (String.isSubstring "tag_m ") made_at_g);
\<close>

text \<open>an instance whose type has a type variable with a sort gives the node of an instance whose
  sort is smaller, as the default instance of a type class gives that of the class below it:
  agq takes its node mq from adm, which is on monoid_add, while agq is on group_add.  The notes
  of mq are not imported at agq; the copies at adm, on a schematic type variable of sort
  monoid_add, apply to the terms of group_add.  agl maps the leaves one by one: every note is
  imported there\<close>

consts tag_mq :: "'a \<Rightarrow> bool"
consts tag_gq :: "'a \<Rightarrow> bool"

concept 'a mq = opq :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + uq :: 'a
concept 'a gq = "'a mq" + ivq :: "'a \<Rightarrow> 'a"

lemma (in mq) mq_rule [simp, concept_export]: "tag_mq (mq.opq \<S> x y) = True"
  sorry
lemma (in gq) gq_rule [simp, concept_export]: "tag_gq (gq.ivq \<S> x) = True"
  sorry

concept_instance adm: "'a::monoid_add mq" where opq = "(+)" (transparent)  uq = "0" (transparent) by -
concept_instance agq: "'a::group_add gq" where mq = adm (transparent)  ivq = "uminus" (transparent) by -

ML_val \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val m = XTest.named thy "adm" and q = XTest.named thy "agq";
  val _ = XTest.check "adm on monoid_add: the note of mq is imported"
    (XTest.has_rule m "mq_rule");
  val _ = XTest.check "agq on group_add, mq = adm: the note of gq is imported, that of mq is not"
    (XTest.has_rule q "gq_rule" andalso not (XTest.has_rule q "mq_rule"));
  val copy = Proof_Context.get_thm ctxt ("adm." ^ the (find_first (String.isSuffix "mq_rule") m));
  val sorts = Term.add_tvars (Thm.prop_of copy) [] |> map (fn (_, S) => commas S);
  val _ = XTest.out ("  sorts of the copy at adm: " ^ commas sorts);
  val _ = XTest.check "the copy at adm is on a schematic type variable of sort monoid_add"
    (sorts = [\<^class>\<open>monoid_add\<close>]);
  fun by_simp t =
    can (Goal.prove ctxt ["a", "b"] [] t) (fn {context, ...} => asm_full_simp_tac context 1);
  val _ = XTest.check "simp proves tag_mq (a + b) on group_add by the copy at adm"
    (by_simp \<^prop>\<open>tag_mq ((a :: 'b::group_add) + b)\<close>);
  val _ = XTest.check "simp proves tag_gq (- a) on group_add by the copy at agq"
    (by_simp \<^prop>\<open>tag_gq (- (a :: 'b::group_add))\<close>);
\<close>

concept_instance agl: "'a::group_add gq" where opq = "(+)" (transparent)  uq = "0" (transparent)  ivq = "uminus" (transparent) by -

ML_val \<open>
  val l = XTest.named \<^theory> "agl";
  val _ = XTest.check "agl on group_add with the leaves mapped: every note is imported"
    (XTest.has_rule l "gq_rule" andalso XTest.has_rule l "mq_rule");
\<close>

ML_val \<open>XTest.finish ()\<close>

end
