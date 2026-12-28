theory Header_Test
  imports Concept.Concept
begin

text \<open>Reading the header of a concept (CONCEPT_DESIGN_D_NOTATION.md 6; texts in 12.5).  Every
  failed check fails the build.\<close>

ML_file "../thread_messages.ML"

ML \<open>
fun check name b = if b then () else error ("Header_Test: failed: " ^ name);
fun reads ctxt s e = Syntax.read_term ctxt s aconv Syntax.read_term ctxt e;
(*the commands of a text run on a theory, starting at pos: the state after them*)
fun state_after pos thy text =
  fold Toplevel.command_exception
    (Outer_Syntax.parse_text thy (K {skip_theory = false, theory = thy}) pos text)
    (Toplevel.make_state (SOME (Context.Theory thy)));
(*the same: the error, and the warnings given meanwhile*)
fun run_at pos thy text =
  let
    val (result, warnings) =
      Thread_Messages.warnings (fn () => Exn.result (fn () => state_after pos thy text) ());
  in
    ((case result of
        Exn.Res _ => NONE
      | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn))),
     warnings)
  end;
val run = run_at Position.none;
(*the text run on the theory fails with a message for which p holds; a failed check shows it*)
fun refused_at pos thy name p text =
  (case #1 (run_at pos thy text) of
    SOME msg => check (name ^ ", got:\n" ^ msg) (p msg)
  | NONE => check (name ^ ", got no error") false);
val refused = refused_at Position.none;
(*a start with line numbers*)
val line_one = Position.put_id "0" Position.start;
val d15 = filter (String.isPrefix "The mixfix syntax");
(*the proposition that a fact of a header says: its rule without the premise C ?\<S>*)
fun stated th = #2 (Logic.dest_implies (Thm.prop_of th));
(*a proposition read here, with its variables schematic, as a fact has them*)
fun schematic ctxt s = Logic.varify_global (Syntax.read_prop ctxt s);

(*H1.7 (item 6, checked last): the table that the header of each concept declared in this
  theory is read with, and the table of the concept once declared*)
val header_tables = Unsynchronized.ref ([]: (string * Concept_Notation.entry list) list);
val declared_tables = Unsynchronized.ref ([]: (string * Concept_Notation.entry list) list);
\<close>

setup \<open>
  Context.theory_map
   (Concept_Package.Header_Reading.add 1 (fn {concept} => fn (ctxt, assumptions) =>
      (header_tables := (concept, Concept_Notation.table_in ctxt concept) :: ! header_tables;
       (ctxt, assumptions))) #>
    Concept_Package.Declared.add 30 (fn name => fn thy =>
      (declared_tables := (name, Concept_Notation.table thy name) :: ! declared_tables; thy)))
\<close>


section \<open>1. The mixfix of a field\<close>

text \<open>both symbols on one line, so that the positions in the table of D15 have one width\<close>

concept 'a ht_magma = elems :: "'a set"
  + mul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<odot>\<close> 70) + cmb :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<oplus>\<close> 65)

concept 'a ht_monoid = "'a ht_magma" + u :: 'a

text \<open>the symbols in the block, and through the major parent in the block of a descendant\<close>

context ht_magma
begin
ML \<open>
val _ = check "a field's symbol in the block" (reads \<^context> "x \<odot> y" "ht_magma.mul \<S> x y");
val _ = check "the priorities of the fields"
  (reads \<^context> "x \<oplus> y \<odot> z" "ht_magma.cmb \<S> x (ht_magma.mul \<S> y z)");
\<close>
end

context ht_monoid
begin
ML \<open>
val _ = check "a parent field's symbol in a descendant's block"
  (reads \<^context> "x \<odot> y" "ht_magma.mul (ht_monoid.ht_magma \<S>) x y");
\<close>
end

ML \<open>
val thy = \<^theory>;
fun here d =
  Protocol_Message.clean_output (Position.here (#pos (the (Concept_Notation.registration thy
    (Concept_Notation.key_name
      [Concept_Notation.Term_Slot, Concept_Notation.Delimiter d, Concept_Notation.Term_Slot])))));

val _ = check "D15 for a field, one row"
  (run thy "concept 'a ht_lat1 = meet :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixr \"\<odot>\" 65)"
    |> (fn (e, ws) =>
      is_none e andalso d15 ws =
        ["The mixfix syntax of \"\<odot>\" is already specified as infixl \<open>\<odot>\<close> 70" ^ here "\<odot>" ^
         ", and the incompatible specification \"infixr \<open>\<odot>\<close> 65\" of the component \"meet\" is ignored"]));
val _ = check "D15 for fields, one table"
  (run thy
    "concept 'a ht_lat2 = meet :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixr \"\<odot>\" 65) + join :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixr \"\<oplus>\" 60)"
    |> (fn (e, ws) =>
      is_none e andalso d15 ws =
        [cat_lines
          ["The mixfix syntax of the following symbols is already specified, and the incompatible specifications are ignored:",
           "  \"\<odot>\"    infixl \<open>\<odot>\<close> 70" ^ here "\<odot>" ^ "   ignored: infixr \<open>\<odot>\<close> 65 of the component \"meet\"",
           "  \"\<oplus>\"    infixl \<open>\<oplus>\<close> 65" ^ here "\<oplus>" ^ "   ignored: infixr \<open>\<oplus>\<close> 60 of the component \"join\""]]));
val _ = check "a field's annotation as in force: no warning"
  (run thy "concept 'a ht_lat3 = meet :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \"\<odot>\" 70)"
    |> (fn (e, ws) => is_none e andalso null (d15 ws)));

(*(structure) in a block's notation: Pure's text, as for notation outside a block*)
val _ = check "(structure) in a block's notation"
  (#1 (run thy "context ht_magma begin notation mul (structure) end") =
    SOME "Bad mixfix declaration for \"mul\"\nAt command \"notation\"");
\<close>

text \<open>the symbols in assumptions: of an own field in its own header, of a field of the major
  parent in the header of a refinement\<close>

concept 'a ht_sg = elems :: "'a set" + bin :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<star>\<close> 70)
  + assumes sg_assoc: "x \<star> y \<star> z = x \<star> (y \<star> z)"

concept 'a ht_refined = "'a ht_magma" + assumes r: "x \<in> elems \<Longrightarrow> x \<odot> x \<in> elems"

ML \<open>
val ctxt = \<^context>;
val _ = check "an own field's symbol in an assumption"
  (stated @{thm ht_sg.sg_assoc} aconv
    schematic ctxt "ht_sg.bin \<S> (ht_sg.bin \<S> x y) z = ht_sg.bin \<S> x (ht_sg.bin \<S> y z)");
val _ = check "the major parent's symbol and name in an assumption of a refinement"
  (stated @{thm ht_refined.r} aconv
    schematic ctxt "x \<in> ht_magma.elems \<S> \<Longrightarrow> ht_magma.mul \<S> x x \<in> ht_magma.elems \<S>");
\<close>

text \<open>an own field's symbol in the where clause of a view\<close>

concept 'a ht_rel = rel :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<lhd>\<close> 50)

concept 'a ht_w = bin2 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<otimes>\<close> 70)
  + r: "'a ht_rel" where rel = "\<lambda>x y. x \<otimes> y = y"

lemma "ht_rel.rel (ht_w.r S) = (\<lambda>x y. ht_w.bin2 S x y = y)" by simp


section \<open>2. Inherited names read through the table (e)\<close>

text \<open>H1.2: the inherited name is read, nothing closes it\<close>

concept 'a ht_pointed = "'a ht_magma" + pt :: 'a + assumes pt_in: "pt \<in> elems"

ML \<open>
val _ = check "H1.2: an inherited name in an assumption"
  (stated @{thm ht_pointed.pt_in} aconv
    schematic \<^context> "ht_pointed.pt \<S> \<in> ht_magma.elems (ht_pointed.ht_magma \<S>)");
\<close>

text \<open>an inherited name in a where clause: it reads the leaf of the concept, so the slot stays a
  leaf, as the shared slot of carrier = carrier does\<close>

concept 'a ht_ring = "'a ht_magma" + add: "'a ht_magma" where elems = elems

ML \<open>
val _ = check "an inherited name in a where clause: the slot stays a leaf"
  (Concept_Type.where_clauses \<^theory> "Header_Test.ht_ring" =
    [("add",
      [(["elems"],
        Syntax.read_term \<^context> "ht_magma.elems (ht_ring.ht_magma (\<S> :: 'a ht_ring))")])]);
\<close>

text \<open>an inherited qualifier in a where clause\<close>

concept 'a ht_mh = MA: "'a ht_magma" + fm :: "'a \<Rightarrow> 'a"

concept 'a ht_gh = "'a ht_mh" + GA: "'a ht_pointed" where ht_magma = MA

lemma "ht_pointed.ht_magma (ht_gh.GA S) = ht_mh.MA (ht_gh.ht_mh S)" by simp

text \<open>design A 2.1: an inherited field and an inherited qualifier that the block of an owner
  concept covers read in the header of a refinement as the block's constants\<close>

concept 'a ht_cov = "'a ht_mh" + w :: 'a

context ht_cov
begin
definition fm :: "'a \<Rightarrow> 'a" where "fm x = w"
definition MA :: "'a ht_magma" where "MA = ht_mh.MA (ht_cov.ht_mh \<S>)"
end

concept 'a ht_cov2 = "'a ht_cov" + assumes a: "fm w = w" and b: "ht_magma.elems MA = {}"

ML \<open>
val ctxt = \<^context>;
val _ = check "a covered field"
  (stated @{thm ht_cov2.a} aconv schematic ctxt "ht_cov.fm \<S> (ht_cov.w \<S>) = ht_cov.w \<S>");
val _ = check "a covered qualifier"
  (stated @{thm ht_cov2.b} aconv schematic ctxt "ht_magma.elems (ht_cov.MA \<S>) = {}");
\<close>


section \<open>3. The tables of where clauses\<close>

text \<open>a symbol of the first view in the where clause of the second\<close>

concept 'a ht_two = o1: "'a ht_rel" + o2: "'a ht_rel" where rel = "\<lambda>x y. y \<lhd> x"

lemma "ht_rel.rel (ht_two.o2 S) = (\<lambda>x y. ht_rel.rel (ht_two.o1 S) y x)" by simp

text \<open>the symbol of a view is not in the table of its own where clause; c uses 'a, which the
  view, all of whose leaves the where clause assigns, does not\<close>

ML \<open>
val _ =
  (case #1 (run \<^theory>
      "concept 'a ht_own = c :: \"'a set\" + o1: \"'a ht_rel\" where rel = \"\<lambda>x y. x \<lhd> y\"") of
    SOME msg =>
      check ("a view's own symbol in its own where clause, got:\n" ^ msg)
        (String.isPrefix "Notation \"\<lhd>\" cannot be resolved" msg)
  | NONE => check "a view's own symbol in its own where clause, got no error" false);
\<close>


section \<open>4. Class 2: assumptions on the structure under views of major parents\<close>

text \<open>ht_drel brings a name and a symbol to the type of ht_magma; only an assumption brings
  them below\<close>

concept 'a ht_drel = "'a ht_magma"

context ht_drel
begin
definition dvd2 :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<lhd>\<close> 50) where "dvd2 x y = (x \<odot> y = y)"
end

text \<open>with a type of its own, on the view to the major parent; a refinement, on the structure:
  the name that only the assumption brings is read, nothing closes it\<close>

concept 'a ht_c2 = "'a ht_magma" + w :: 'a
  + assumes d: "ht_drel (ht_c2.ht_magma \<S>)" and n: "dvd2 w w"

concept 'a ht_c2r = "'a ht_magma" + assumes d: "ht_drel \<S>" and n: "x \<in> elems \<Longrightarrow> dvd2 x x"

text \<open>class 2 with a type constraint on the predicate: constraints do not count for the class\<close>

concept 'a ht_c2t = "'a ht_magma" + w :: 'a
  + assumes d: "(ht_drel :: 'a ht_magma \<Rightarrow> bool) (ht_c2t.ht_magma \<S>)" and n: "dvd2 w w"

ML \<open>
val ctxt = \<^context>;
val _ = check "class 2 on the view to the major parent"
  (stated @{thm ht_c2.n} aconv
    schematic ctxt "ht_drel.dvd2 (ht_c2.ht_magma \<S>) (ht_c2.w \<S>) (ht_c2.w \<S>)");
val _ = check "class 2 on the structure of a refinement"
  (stated @{thm ht_c2r.n} aconv
    schematic ctxt "x \<in> ht_magma.elems \<S> \<Longrightarrow> ht_drel.dvd2 \<S> x x");
val _ = check "class 2 with a type constraint on the predicate"
  (stated @{thm ht_c2t.n} aconv
    schematic ctxt "ht_drel.dvd2 (ht_c2t.ht_magma \<S>) (ht_c2t.w \<S>) (ht_c2t.w \<S>)");
\<close>

text \<open>H1.5: the where clause of a view reads the symbol that class 2 brings, as the block does,
  not that of the view before it\<close>

concept 'a ht_x = "'a ht_magma" + o1: "'a ht_rel" + l: "'a ht_rel" where rel = "\<lambda>x y. x \<lhd> y"
  + assumes d: "ht_drel (ht_x.ht_magma \<S>)"

lemma "ht_rel.rel (ht_x.l S) = ht_drel.dvd2 (ht_x.ht_magma S)" by simp

text \<open>The early pass for where sees a parent edge written through an abbreviation.
  The last abbreviation uses a view that exists only on the final pass.\<close>

concept 'a ht_ab = "'a ht_magma" + o1: "'a ht_rel" + l: "'a ht_rel" where rel = "\<lambda>x y. x \<lhd> y"
  + abbrevs ?d = "ht_drel (ht_ab.ht_magma \<S>)"
  + assumes d: "?d"
  + abbrevs ?l = "ht_ab.l \<S>"
  + assumes a: "ht_rel ?l"

lemma "ht_rel.rel (ht_ab.l S) = ht_drel.dvd2 (ht_ab.ht_magma S)" by simp
lemma (in ht_ab) through_abbrev: "?l = ht_ab.l \<S>" by (rule refl)

text \<open>The same with the term bindings of the assumes clauses themselves.\<close>

concept 'a ht_aw = "'a ht_magma" + o1: "'a ht_rel" + l: "'a ht_rel" where rel = "\<lambda>x y. x \<lhd> y"
  + assumes d: "?d" where ?d = "ht_drel (ht_aw.ht_magma \<S>)"
  + assumes a: "ht_rel ?l" where ?l = "ht_aw.l \<S>"

lemma "ht_rel.rel (ht_aw.l S) = ht_drel.dvd2 (ht_aw.ht_magma S)" by simp

text \<open>class 2 written with a composite name (7.3), on the hierarchy of Composite_Test: hc5.hc3 is
  hc4.hc3 (hc5.hc4 S)\<close>

concept 'a hc1 = hc1f :: "'a set"
concept 'a hc2 = "'a hc1" + hc2f :: 'a
concept 'a hc3 = "'a hc2"
concept 'a hc4 = "'a hc3" + hc4f :: 'a
concept 'a hc5 = "'a hc4" + hc5f :: 'a
concept 'a hcd = "'a hc2"

context hcd
begin
definition ed :: "'a set" where "ed = hc1f"
end

concept 'a hcx = "'a hc5" + assumes d: "hcd (hc5.hc3 \<S>)" and n: "ed = {}"

ML \<open>
val _ = check "class 2 through a composite name"
  (stated @{thm hcx.n} aconv schematic \<^context> "hcd.ed (hc4.hc3 (hc5.hc4 \<S>)) = {}");
\<close>


section \<open>5. Class 4: assumptions on other structures\<close>

text \<open>ht_cg brings a symbol that nothing else here has; hqt gives structures of it\<close>

concept 'a ht_cg = cg_e :: "'a set" + op5 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<diamond>\<close> 70)
  + assumes cg_triv: "True"

axiomatization hqt :: "'a set \<Rightarrow> 'a ht_cg"

text \<open>in writing order: the symbol that an earlier assumption brings, in the structure of a later
  one and in an assumption that says no structure; the same with a mark of the whole statement\<close>

concept 'a ht_wo = "'a ht_magma" + N :: "'a set" + a5 :: 'a + b5 :: 'a
  + assumes q: "ht_cg (hqt N)" and c: "ht_cg (hqt {a5 \<diamond> b5})" and e: "a5 \<diamond> b5 = b5"

concept 'a ht_wm = "'a ht_magma" + N :: "'a set" + a5 :: 'a + b5 :: 'a
  + assumes q: "ht_cg (hqt N)" (structure) and c: "ht_cg (hqt {a5 \<diamond> b5})"

text \<open>an annotation around the whole assumption: a mark means its first argument, as at the exit
  of a check\<close>

concept 'a ht_wa = "'a ht_magma" + N :: "'a set" + a5 :: 'a + b5 :: 'a
  + assumes q: "ht_cg (hqt N) \<lbrakk>structure: ht_cg (hqt N)\<rbrakk>" and e: "a5 \<diamond> b5 = b5"

ML \<open>
val ctxt = \<^context>;
val _ = check "class 4: an earlier assumption's symbol in a later structure"
  (stated @{thm ht_wo.c} aconv
    schematic ctxt
      "Header_Test.ht_cg (hqt {ht_cg.op5 (hqt (ht_wo.N \<S>)) (ht_wo.a5 \<S>) (ht_wo.b5 \<S>)})");
val _ = check "class 4: the symbol in an assumption that says no structure"
  (stated @{thm ht_wo.e} aconv
    schematic ctxt "ht_cg.op5 (hqt (ht_wo.N \<S>)) (ht_wo.a5 \<S>) (ht_wo.b5 \<S>) = ht_wo.b5 \<S>");
val _ = check "class 4 with an annotation around the whole statement"
  (stated @{thm ht_wa.e} aconv
    schematic ctxt "ht_cg.op5 (hqt (ht_wa.N \<S>)) (ht_wa.a5 \<S>) (ht_wa.b5 \<S>) = ht_wa.b5 \<S>");
val _ = check "class 4 with a mark of the whole statement"
  (stated @{thm ht_wm.c} aconv
    schematic ctxt
      "Header_Test.ht_cg (hqt {ht_cg.op5 (hqt (ht_wm.N \<S>)) (ht_wm.a5 \<S>) (ht_wm.b5 \<S>)})");

(*12.2's header text: the assumption that brings it written later; the same with marks of the
  whole statement*)
fun reverse_order (c_mark, q_mark) =
  refused \<^theory> ("class 4: a symbol that only a later assumption brings" ^ c_mark ^ q_mark)
    (fn msg => msg =
      cat_lines
        ["Notation \"\<diamond>\" cannot be resolved inside \"ht_cg (hqt {a5 \<diamond> b5})\"",
         "Please write its structure: \"\<diamond>\<^bsub>ht_cg (hqt N)\<^esub>\"",
         "At command \"concept\""])
    ("concept 'a ht_wr = \"'a ht_magma\" + N :: \"'a set\" + a5 :: 'a + b5 :: 'a\n" ^
     "  + assumes c: \"ht_cg (hqt {a5 \<diamond> b5})\"" ^ c_mark ^ " and q: \"ht_cg (hqt N)\"" ^ q_mark);
val _ = List.app reverse_order [("", ""), (" (structure)", ""), ("", " (structure)")];
(*the assumption itself brings it: no structure provides it here*)
val _ =
  refused \<^theory> "class 4: a symbol that only the assumption itself brings"
    (fn msg => msg =
      cat_lines
        ["Notation \"\<diamond>\" cannot be resolved: no implicit structure here provides it",
         "Please write \"\<diamond>\<^bsub>the structure\<^esub>\" to say which structure is meant",
         "At command \"concept\""])
    "concept 'a ht_ws = \"'a ht_magma\" + a5 :: 'a + b5 :: 'a + assumes q: \"ht_cg (hqt {a5 \<diamond> b5})\"";

(*12.3, naming the assumption*)
val _ =
  refused \<^theory> "class 4: a type variable that is no type parameter"
    (fn msg => msg =
      cat_lines
        ["Extra type variable 'b in concept \"ht_xt\": every type variable must be a type parameter of the concept",
         "The assumption \"q\" may need a type annotation on the term \"{}\"",
         "At command \"concept\""])
    "concept 'a ht_xt = \"'a ht_magma\" + assumes q: \"ht_cg (hqt {})\"";
\<close>

text \<open>a variable of the for: no source, in the header as in the stored concept\<close>

concept 'a ht_fv = "'a ht_magma" + a5 :: 'a + assumes q: "ht_cg (hqt M)" for M :: "'a set"

ML \<open>
fun has_concept name concept =
  exists (fn e => #concept e = concept) (the (AList.lookup (op =) (! header_tables) name));
val _ = check "class 4 in the header's table"
  (has_concept \<^const_name>\<open>ht_wo\<close> \<^const_name>\<open>ht_cg\<close>);
val _ = check "a variable of the for: no class 4"
  (not (has_concept \<^const_name>\<open>ht_fv\<close> \<^const_name>\<open>ht_cg\<close>));
\<close>

text \<open>the pre-read corner (H1.2): in its own structure term, + reads as plus, which the axiom keeps;
  elsewhere as the operation of that structure\<close>

concept 'a ht_mg = mgadd :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>+\<close> 65)

axiomatization hmG :: "int \<Rightarrow> int ht_mg"

concept 'a ht_pr = "'a ht_magma" + m :: int
  + assumes g: "ht_mg (hmG (m + 1))" and h: "m + m = m"

ML \<open>
val ctxt = \<^context>;
val _ = check "the pre-read corner: the axiom keeps plus"
  (stated @{thm ht_pr.g} aconv schematic ctxt "Header_Test.ht_mg (hmG (plus (ht_pr.m \<S>) 1))");
val _ = check "the pre-read corner: elsewhere the structure's operation"
  (stated @{thm ht_pr.h} aconv
    schematic ctxt
      "ht_mg.mgadd (hmG (plus (ht_pr.m \<S>) 1)) (ht_pr.m \<S>) (ht_pr.m \<S>) = ht_pr.m \<S>");
\<close>

text \<open>5.10: a whole assumption that is a trigger, an instance's name, says its concept of the
  instance.  hpw has a host of its own, ht_host: an instance without parameters brings its symbols
  to the table of its host (6.3.2 class 5), and no concept below ht_magma has \<open>\<diamond>\<close> here\<close>

concept 'a ht_host = ho_e :: "'a set"

axiomatization hoF :: "'a \<Rightarrow> 'a ht_host"

concept_instance (in ht_host) hpw: ht_cg
  where cg_e = "ht_host.ho_e \<S>" (transparent)  op5 = "\<lambda>x y. x" (transparent)
  by -

concept 'a ht_wt = "'a ht_host" + a5 :: 'a + assumes q: "hpw" and c: "a5 \<diamond> a5 = a5"

ML \<open>
val ctxt = \<^context>;
val _ = check "5.10: the instance's name as an assumption"
  (stated @{thm ht_wt.q} aconv
    schematic ctxt "Header_Test.ht_cg (ht_host.hpw (ht_wt.ht_host \<S>))");
val _ = check "5.10: the symbol, which the major parent brings too (class 5)"
  (stated @{thm ht_wt.c} aconv
    schematic ctxt
      "ht_cg.op5 (ht_host.hpw (ht_wt.ht_host \<S>)) (ht_wt.a5 \<S>) (ht_wt.a5 \<S>) = ht_wt.a5 \<S>");
\<close>

text \<open>the same with the structure written at the instance's name.  The structure is hoF a5, not a
  field: a field of ht_host would bring \<open>\<diamond>\<close> itself (6.3.2 classes 3 and 5)\<close>

concept 'a ht_ws = "'a ht_magma" + a5 :: 'a
  + assumes q: "hpw\<^bsub>hoF a5\<^esub>" and c: "a5 \<diamond> a5 = a5"

ML \<open>
val ctxt = \<^context>;

val _ = check "5.10: the instance's name with its structure as an assumption"
  (stated @{thm ht_ws.q} aconv
    schematic ctxt "Header_Test.ht_cg (ht_host.hpw (hoF (ht_ws.a5 \<S>)))");

val _ = check "5.10: the symbol that it brings, with its structure"
  (stated @{thm ht_ws.c} aconv
    schematic ctxt
      "ht_cg.op5 (ht_host.hpw (hoF (ht_ws.a5 \<S>))) (ht_ws.a5 \<S>) (ht_ws.a5 \<S>) = ht_ws.a5 \<S>");
\<close>

text \<open>the same with a mark after it, and with the instance's type written around it: the head is
  found under the type (5.10), so the one with the type is accepted and states what the one
  without it states; without the mark too.  A probe: each runs on this theory\<close>

ML \<open>
(*the facts of the concept of the name that the text declares on thy, as stated, and the context
  they print in; or the error*)
fun facts_of thy name text facts =
  Exn.result (fn () =>
    let
      val ctxt = Proof_Context.init_global (Toplevel.theory_of (state_after Position.none thy text));
    in (ctxt, map (stated o Proof_Context.get_thm ctxt o prefix (name ^ ".")) facts) end) ();
(*the facts q and c of the concept of the name with the assumption q*)
fun ht_w name q =
  facts_of \<^theory> name
    ("concept 'a " ^ name ^ " = \"'a ht_magma\" + a5 :: 'a\n" ^
     "  + assumes q: \"" ^ q ^ "\" and c: \"a5 \<diamond> a5 = a5\"") ["q", "c"];
fun shown (Exn.Res (ctxt, ts)) =
      Protocol_Message.clean_output
        (cat_lines (map (Print_Mode.setmp [] (Syntax.string_of_term ctxt)) ts))
  | shown (Exn.Exn exn) = Protocol_Message.clean_output (Runtime.exn_message exn);
(*the facts of the concept of the name are those of ht_ws*)
fun ht_ws_facts name (Exn.Res (ctxt, ts)) =
      let val a5 = name ^ ".a5 \<S>" in
        eq_list (op aconv) (ts, map (schematic ctxt)
          ["Header_Test.ht_cg (ht_host.hpw (hoF (" ^ a5 ^ ")))",
           "ht_cg.op5 (ht_host.hpw (hoF (" ^ a5 ^ "))) (" ^ a5 ^ ") (" ^ a5 ^ ") = " ^ a5])
      end
  | ht_ws_facts _ (Exn.Exn _) = false;
(*the one with the type first: H1.7 below compares each declaration with the last header read
  under its name, which must not be that of a refused run with the type*)
val typed = ht_w "ht_wy" "(hpw\<^bsub>hoF a5\<^esub> :: 'a ht_cg) \<lbrakk>structure\<rbrakk>";
val untyped = ht_w "ht_wy" "hpw\<^bsub>hoF a5\<^esub> \<lbrakk>structure\<rbrakk>";
val _ =
  check ("5.10: a type around the instance's name with its structure, a mark after it: as " ^
      "without the type, got:\n" ^ shown typed ^ "\nwithout the type:\n" ^ shown untyped)
    (case (typed, untyped) of
      (Exn.Res (_, ts), Exn.Res (_, us)) => eq_list (op aconv) (ts, us)
    | _ => false);
val _ =
  check ("5.10: the facts with the type, those of ht_ws, got:\n" ^ shown typed)
    (ht_ws_facts "ht_wy" typed);
val typed_whole = ht_w "ht_wz" "(hpw\<^bsub>hoF a5\<^esub> :: 'a ht_cg)";
val _ =
  check ("5.10: a type around the instance's name with its structure, no mark: the facts of " ^
      "ht_ws, got:\n" ^ shown typed_whole)
    (ht_ws_facts "ht_wz" typed_whole);
\<close>

text \<open>the same with the long name of the instance\<close>

concept 'a ht_ln = "'a ht_magma" + a5 :: 'a
  + assumes q: "ht_host.hpw (hoF a5)" and c: "a5 \<diamond> a5 = a5"

ML \<open>
val ctxt = \<^context>;

val _ = check "5.10: the long name of an instance as an assumption"
  (stated @{thm ht_ln.q} aconv
    schematic ctxt "Header_Test.ht_cg (ht_host.hpw (hoF (ht_ln.a5 \<S>)))");

val _ = check "5.10: the symbol that it brings, with the long name"
  (stated @{thm ht_ln.c} aconv
    schematic ctxt
      "ht_cg.op5 (ht_host.hpw (hoF (ht_ln.a5 \<S>))) (ht_ln.a5 \<S>) (ht_ln.a5 \<S>) = ht_ln.a5 \<S>");
\<close>

text \<open>the same with a composite name of a view: hs2.ht_cg is hs1.ht_cg (hs2.hs1 S)\<close>

concept 'a hs1 = "'a ht_cg" + hs1f :: 'a
concept 'a hs2 = "'a hs1" + hs2f :: 'a
axiomatization hi :: "'a \<Rightarrow> 'a hs2"
concept 'a ht_lc = a5 :: 'a + assumes q: "hs2.ht_cg (hi a5)" and c: "a5 \<diamond> a5 = a5"

ML \<open>
val ctxt = \<^context>;
val _ = check "5.10: a composite name as an assumption"
  (stated @{thm ht_lc.q} aconv
    schematic ctxt "Header_Test.ht_cg (hs1.ht_cg (hs2.hs1 (hi (ht_lc.a5 \<S>))))");
val _ = check "5.10: the symbol that it brings, with a composite name"
  (stated @{thm ht_lc.c} aconv
    schematic ctxt
      "ht_cg.op5 (hs1.ht_cg (hs2.hs1 (hi (ht_lc.a5 \<S>)))) (ht_lc.a5 \<S>) (ht_lc.a5 \<S>) = ht_lc.a5 \<S>");
\<close>

text \<open>a structure that cannot be read yet, as the assumption that brings its symbol comes later:
  the error of an assumption of class 4 checked alone (H1.2), whether the concept fact is written
  as C K, with a long name, or with a trigger at its head, explicit or implicit\<close>

axiomatization hmF :: "'a \<Rightarrow> 'a ht_magma"

concept_instance (in ht_magma) hpx: ht_cg
  where cg_e = "X" (transparent)  op5 = "ht_magma.mul \<S>" (transparent)
  for X :: "'a set"
  by -

ML \<open>
(*H1.2: the assumption quoted, and the structure to write*)
fun named quoted written =
  cat_lines
   ["Notation \"\<diamond>\" (line 1) cannot be resolved inside \"" ^ quoted ^ "\" (line 1)",
    "Please write its structure: \"\<diamond>\<^bsub>" ^ written ^ "\<^esub>\"",
    "At command \"concept\" (line 1)"];
val _ =
  [("hpw\<^bsub>hoF (a5 \<diamond> a5)\<^esub>", "hpw\<^bsub>hoF (a5 \<diamond> a5)\<^esub>"),
   ("hpx {a5 \<diamond> a5}", "hpx {a5 \<diamond> a5}"),
   ("ht_host.hpw (hoF (a5 \<diamond> a5))", "ht_cg (ht_host.hpw (hoF (a5 \<diamond> a5)))")]
  |> List.app (fn (q, quoted) =>
    refused_at line_one \<^theory>
      ("5.10: a symbol in the structure of " ^ q ^ " that only a later assumption brings")
      (fn msg => msg = named quoted "ht_cg (hqt N)")
      ("concept 'a ht_wl = \"'a ht_magma\" + a5 :: 'a + N :: \"'a set\" " ^
       "+ assumes q: \"" ^ q ^ "\" and p: \"ht_cg (hqt N)\""));
\<close>

text \<open>the assumption that a message quotes has its position, also where it is a structure term\<close>

ML \<open>
val _ = ["ht_cg (hqt {a5 \<diamond> a5})", "ht_host.hpw (hoF (a5 \<diamond> a5))"] |> List.app (fn c =>
  refused_at line_one \<^theory> "the position of the assumption"
    (fn msg =>
      String.isPrefix "Notation \"\<diamond>\" (line 2) cannot be resolved inside \"ht_cg (" msg andalso
      String.isSubstring (if String.isPrefix "ht_cg" c then c ^ "\" (line 2)" else c ^ ")\" (line 2)") msg)
    ("concept 'a ht_wp = \"'a ht_magma\" + N :: \"'a set\" + a5 :: 'a\n" ^
     "  + assumes c: \"" ^ c ^ "\" and q: \"ht_cg (hqt N)\""));
\<close>

text \<open>the later assumption that H1.2 names is the first that provides the symbol, however it is
  written; where it has a trigger at its head, as C e with e as written; none whose for closes
  it.  The structure of ht_host there is hoF a5, not a field: a field of ht_host would bring
  \<open>\<diamond>\<close> (see ht_hm below)\<close>

ML \<open>
fun hy asms =
  "concept 'a ht_hy = \"'a ht_magma\" + N :: \"'a set\" + a5 :: 'a " ^
  "+ assumes " ^ asms;
val general =
  cat_lines
   ["Notation \"\<diamond>\" (line 1) cannot be resolved: no implicit structure here provides it",
    "Please write \"\<diamond>\<^bsub>the structure\<^esub>\" to say which structure is meant",
    "At command \"concept\" (line 1)"];
fun refused_with text asms =
  refused_at line_one \<^theory> ("H1.2: " ^ asms) (fn msg => msg = text) (hy asms);
val in_set = "ht_cg (hqt {a5 \<diamond> a5})";
val q_set = "q: \"" ^ in_set ^ "\"";
val by_F = "ht_cg hpw\<^bsub>hoF a5\<^esub>";
val p_F = "\"hpw\<^bsub>hoF a5\<^esub>\"";
val _ = refused_with (named "hpw\<^bsub>hoF (a5 \<diamond> a5)\<^esub>" by_F)
  ("q: \"hpw\<^bsub>hoF (a5 \<diamond> a5)\<^esub>\" and p: " ^ p_F);
val _ = refused_with (named "ht_cg (ht_host.hpw (hoF (a5 \<diamond> a5)))" by_F)
  ("q: \"ht_host.hpw (hoF (a5 \<diamond> a5))\" and p: " ^ p_F);
val _ = refused_with (named in_set by_F) (q_set ^ " and p: " ^ p_F);
val _ = refused_with (named in_set "ht_cg (hpx N)") (q_set ^ " and p: \"hpx N\"");
val _ = refused_with (named in_set by_F) (q_set ^ " and p1: " ^ p_F ^ " and p2: \"ht_cg (hqt N)\"");
val _ = refused_with (named in_set "ht_cg (hqt N)") (q_set ^ " and p1: \"ht_cg (hqt N)\" and p2: " ^ p_F);
val _ = refused_with general (q_set ^ " and p: \"hpw\<^bsub>K\<^esub>\" for K :: \"'a ht_host\"");
\<close>

text \<open>a field of ht_host brings the symbol of its instance hpw (6.3.2 classes 3 and 5): with one, the
  header of the first row above reads\<close>

concept 'a ht_hm = "'a ht_magma" + M :: "'a ht_host" + a5 :: 'a
  + assumes q: "hpw\<^bsub>hoF (a5 \<diamond> a5)\<^esub>" and p: "hpw\<^bsub>M\<^esub>"

ML \<open>
val _ = check "class 5 through a field"
  (stated @{thm ht_hm.q} aconv
    schematic \<^context>
      ("Header_Test.ht_cg (ht_host.hpw (hoF (ht_cg.op5 (ht_host.hpw (ht_hm.M \<S>)) " ^
       "(ht_hm.a5 \<S>) (ht_hm.a5 \<S>))))"));
\<close>

text \<open>below the host of hpw its symbol is in the table from the instance's declaration on (6.3.2
  class 5): there the same assumptions read, the bare instance name as the later one\<close>

concept 'a ht_hw = "'a ht_host" + a5 :: 'a
  + assumes q: "ht_cg (hqt {a5 \<diamond> a5})" and p: "hpw"

ML \<open>
val _ = check "class 5 in a header below the host"
  (stated @{thm ht_hw.q} aconv
    schematic \<^context>
      ("Header_Test.ht_cg (hqt {ht_cg.op5 (ht_host.hpw (ht_hw.ht_host \<S>)) (ht_hw.a5 \<S>) " ^
       "(ht_hw.a5 \<S>)})"));
\<close>

text \<open>the structure that it names, written, reads\<close>

concept 'a ht_hf = "'a ht_magma" + a5 :: 'a
  + assumes q: "ht_cg (hqt {a5 \<diamond>\<^bsub>ht_cg hpw\<^bsub>hoF a5\<^esub>\<^esub> a5})" and p: "hpw\<^bsub>hoF a5\<^esub>"

ML \<open>

val _ = check "H1.2: the structure named, written"
  (stated @{thm ht_hf.q} aconv
    schematic \<^context>
      ("Header_Test.ht_cg (hqt {ht_cg.op5 (ht_host.hpw (hoF (ht_hf.a5 \<S>))) (ht_hf.a5 \<S>) " ^
       "(ht_hf.a5 \<S>)})"));
\<close>

text \<open>two marks in an assumption, on a field and on a variable that its closure binds: in the order
  written (4.3)\<close>

concept 'a ht_or = M: "'a ht_cg" + a5 :: 'a
  + assumes mk: "ht_cg M \<lbrakk>structure\<rbrakk> \<Longrightarrow> ht_cg (K::'a ht_cg) \<lbrakk>structure\<rbrakk> \<Longrightarrow> a5 \<diamond> a5 = a5"
    and km: "ht_cg (K::'a ht_cg) \<lbrakk>structure\<rbrakk> \<Longrightarrow> ht_cg M \<lbrakk>structure\<rbrakk> \<Longrightarrow> a5 \<diamond> a5 = a5"

ML \<open>
val ctxt = \<^context>;
val _ = check "an assumption: the mark on the field first"
  (stated @{thm ht_or.mk} aconv
    schematic ctxt
      ("ht_cg (ht_or.M (\<S>::'a ht_or)) \<Longrightarrow> ht_cg (K::'a ht_cg) \<Longrightarrow> " ^
       "ht_cg.op5 (ht_or.M \<S>) (ht_or.a5 \<S>) (ht_or.a5 \<S>) = ht_or.a5 \<S>"));
val _ = check "an assumption: the mark on the closure's variable first"
  (stated @{thm ht_or.km} aconv
    schematic ctxt
      ("ht_cg (K::'a ht_cg) \<Longrightarrow> ht_cg (ht_or.M \<S>) \<Longrightarrow> " ^
       "ht_cg.op5 K (ht_or.a5 \<S>) (ht_or.a5 \<S>) = ht_or.a5 \<S>"));
\<close>

text \<open>6.11's filter: a whole assumption whose head is a name that reads as no concept fact is
  not of class 4, so it is not checked alone, before the assumption that brings its symbol\<close>

context ht_magma
begin
definition hcomm :: "'a \<Rightarrow> 'a set \<Rightarrow> bool" where "hcomm x M = (x \<in> M \<inter> elems)"
end

concept 'a ht_fl = "'a ht_magma" + N :: "'a set" + a5 :: 'a + b5 :: 'a
  + assumes c: "hcomm (a5 \<diamond> b5) N" and q: "ht_cg (hqt N)"

ML \<open>
val _ = check "6.11's filter"
  (stated @{thm ht_fl.c} aconv
    schematic \<^context>
      ("ht_magma.hcomm (ht_fl.ht_magma \<S>) " ^
       "(ht_cg.op5 (hqt (ht_fl.N \<S>)) (ht_fl.a5 \<S>) (ht_fl.b5 \<S>)) (ht_fl.N \<S>)"));
\<close>

text \<open>the same with the structure written, whose type says the concept: not that of another
  concept with an instance of the name\<close>

concept 'a ht_o = oe :: "'a set"
concept_instance (in ht_o) hcomm: ht_cg
  where cg_e = "B" (transparent)  op5 = "\<lambda>_ _. b" (transparent)
  for b :: 'a and B :: "'a set"
  by -

concept 'a ht_fm = "'a ht_magma" + M :: "'a ht_magma" + N :: "'a set" + a5 :: 'a + b5 :: 'a
  + assumes c: "hcomm\<^bsub>M\<^esub> (a5 \<diamond> b5) N" and q: "ht_cg (hqt N)"

ML \<open>
val _ = check "6.11's filter, the structure written"
  (stated @{thm ht_fm.c} aconv
    schematic \<^context>
      ("ht_magma.hcomm (ht_fm.M \<S>) " ^
       "(ht_cg.op5 (hqt (ht_fm.N \<S>)) (ht_fm.a5 \<S>) (ht_fm.b5 \<S>)) (ht_fm.N \<S>)"));
\<close>

text \<open>the same with a structure written that cannot be read yet: it counts as far as it is known
  without its copies, so its type still says the concept\<close>

concept 'a ht_fn = "'a ht_magma" + N :: "'a set" + a5 :: 'a + b5 :: 'a
  + assumes c: "hcomm\<^bsub>hmF (a5 \<diamond> b5)\<^esub> a5 N" and q: "ht_cg (hqt N)"

ML \<open>
val _ = check "6.11's filter, a structure that cannot be read yet"
  (stated @{thm ht_fn.c} aconv
    schematic \<^context>
      ("ht_magma.hcomm (hmF (ht_cg.op5 (hqt (ht_fn.N \<S>)) (ht_fn.a5 \<S>) (ht_fn.b5 \<S>))) " ^
       "(ht_fn.a5 \<S>) (ht_fn.N \<S>)"));
\<close>

text \<open>H1.2 names no later assumption with a trigger at its head whose head reads as no concept
  fact (here the definition hcomm, by type), or whose candidates give more than one concept\<close>

ML \<open>
val _ = refused_at line_one \<^theory> "H1.2: a later head that reads as no concept fact"
  (fn msg => msg = general) (hy (q_set ^ " and p: \"hcomm a5 N\""));
\<close>

concept 'a ht_o2 = oe2 :: "'a set"
concept_instance (in ht_o2) hcomm: hs1
  where cg_e = "B" (transparent)  op5 = "\<lambda>_ _. b" (transparent)  hs1f = "b" (transparent)
  for b :: 'a and B :: "'a set"
  by -

ML \<open>
val _ = refused_at line_one \<^theory> "H1.2: a later head whose candidates give two concepts"
  (fn msg => msg = general)
  ("concept 'a ht_hz = \"'a ht_magma\" + o1: \"'a ht_o\" + o2: \"'a ht_o2\" + N :: \"'a set\" " ^
   "+ a5 :: 'a + assumes " ^ q_set ^ " and p: \"hcomm\<^bsub>undefined\<^esub> a5 N\"");
\<close>


section \<open>1b. Abbreviations in a whole assumption (O4)\<close>

text \<open>expanded for the class, the user's or a library's, as the check expands them\<close>

abbreviation (input) hdr :: "'a ht_magma \<Rightarrow> bool" where "hdr \<equiv> ht_drel"
abbreviation (input) hdr2 :: "'a ht_magma \<Rightarrow> bool" where "hdr2 \<equiv> hdr"
abbreviation (input) mview :: "'a ht_monoid \<Rightarrow> 'a ht_magma" where "mview \<equiv> ht_monoid.ht_magma"
abbreviation (input) hdrc :: "'a ht_magma \<Rightarrow> bool"
  where "hdrc S \<equiv> ht_drel S \<and> finite (ht_magma.elems S)"

concept 'a ht_ab1 = "'a ht_magma" + assumes d: "hdr \<S>" and n: "x \<in> elems \<Longrightarrow> dvd2 x x"
concept 'a ht_ab2 = "'a ht_monoid" + assumes d: "ht_drel (mview \<S>)" and n: "x \<in> elems \<Longrightarrow> dvd2 x x"
concept 'a ht_ab3 = "'a ht_magma" + assumes d: "hdr2 \<S>" and n: "x \<in> elems \<Longrightarrow> dvd2 x x"
concept 'a ht_ab4 = "'a ht_magma" + assumes d: "hdrc \<S>"

ML \<open>
val ctxt = \<^context>;
val on_S = schematic ctxt "x \<in> ht_magma.elems \<S> \<Longrightarrow> ht_drel.dvd2 \<S> x x";
val _ = check "an abbreviation at the head" (stated @{thm ht_ab1.n} aconv on_S);
val _ = check "an abbreviation whose right side has another" (stated @{thm ht_ab3.n} aconv on_S);
val _ = check "an abbreviation of a view in the structure"
  (stated @{thm ht_ab2.n} aconv
    schematic ctxt
      "x \<in> ht_magma.elems (ht_monoid.ht_magma \<S>) \<Longrightarrow> ht_drel.dvd2 (ht_monoid.ht_magma \<S>) x x");
fun has_key thy concept key = exists (fn e => #key e = key) (Concept_Notation.table thy concept);
val _ = check "an abbreviation of a conjunction is no source"
  (not (has_key \<^theory> \<^const_name>\<open>ht_ab4\<close> "dvd2"));
\<close>

text \<open>class 4 through an abbreviation at the head (ht_cg and hqt: section 5)\<close>

abbreviation (input) hcg :: "'a ht_cg \<Rightarrow> bool" where "hcg \<equiv> ht_cg"

concept 'a ht_ab5 = "'a ht_magma" + N :: "'a set" + a5 :: 'a
  + assumes q: "hcg (hqt N)" and c: "a5 \<diamond> a5 = a5"

ML \<open>
val _ = check "class 4 through an abbreviation at the head"
  (stated @{thm ht_ab5.c} aconv
    schematic \<^context> "ht_cg.op5 (hqt (ht_ab5.N \<S>)) (ht_ab5.a5 \<S>) (ht_ab5.a5 \<S>) = ht_ab5.a5 \<S>");
\<close>

text \<open>H1.2 for such an assumption: a later one is named as written where it is written as C K,
  else by its expanded C K; the one checked is quoted as written\<close>

ML \<open>
val _ = refused_at line_one \<^theory> "H1.2: a later assumption through an abbreviation"
  (fn msg => msg = named in_set "ht_cg (hqt N)")
  (hy (q_set ^ " and p1: \"hcg (hqt N)\" and p2: " ^ p_F));
val _ = refused_at line_one \<^theory> "H1.2: the assumption checked, through an abbreviation"
  (fn msg => msg = named "hcg (hqt {a5 \<diamond> a5})" "ht_cg (hqt N)")
  (hy "q: \"hcg (hqt {a5 \<diamond> a5})\" and p: \"ht_cg (hqt N)\"");
val _ = refused_at line_one \<^theory> "H1.2: a later assumption written as C K, with a type in K"
  (fn msg => msg = named in_set "ht_cg (hqt (N::'a set))")
  (hy (q_set ^ " and p: \"ht_cg (hqt (N :: 'a set))\""));
\<close>

text \<open>cost 26 (design 6, 12.3): an assumption whose class shows only once it is read.  The
  header classifies it by its written shape, the stored concept by the checked proposition; where
  the two differ, the header is refused at the first such assumption, with the concept fact that
  it is, printed in the header's context, a major parent's view hidden.  (1) the whole assumption
  is a name that reads as an abbreviation: no class in the header, class 2 stored; (2) the
  structure term is such a name, which reads as the structure under the view of a major parent:
  class 4 in the header, class 2 stored\<close>

context ht_magma
begin
abbreviation hab where "hab \<equiv> ht_drel \<S>"
end

context ht_monoid
begin
abbreviation hmon where "hmon \<equiv> ht_monoid.ht_magma \<S>"
end

ML \<open>
(*12.3's text for the assumption a, with the concept fact to write; pos: what a position of line
  1 adds*)
fun not_shown pos a fact =
  cat_lines
   ["The assumption \"" ^ a ^ "\"" ^ pos ^ " is read as a concept fact that its text does not show",
    "Please write it as \"" ^ fact ^ "\"",
    "At command \"concept\"" ^ pos];
val _ =
  refused_at line_one \<^theory> "cost 26 (1): the assumption is a name"
    (fn msg => msg = not_shown " (line 1)" "a" "ht_drel \<S>")
    "concept 'a ht_c26a = \"'a ht_magma\" + assumes a: \"hab\" and n: \"x \<in> elems \<Longrightarrow> dvd2 x x\"";
val _ =
  refused \<^theory> "cost 26 (2): the structure is a name"
    (fn msg => msg = not_shown "" "cm" "ht_drel \<S>")
    ("concept 'a ht_c26c = \"'a ht_monoid\"\n" ^
     "  + assumes cm: \"ht_drel hmon\" and n: \"x \<in> elems \<Longrightarrow> dvd2 x x\"" ^
     " and s: \"x \<in> elems \<Longrightarrow> x \<lhd> x\"");
\<close>

text \<open>written as the text says: accepted, and the name that the assumption brings is read\<close>

concept 'a ht_c26a = "'a ht_magma" + assumes a: "ht_drel \<S>" and n: "x \<in> elems \<Longrightarrow> dvd2 x x"
concept 'a ht_c26c = "'a ht_monoid"
  + assumes cm: "ht_drel \<S>" and n: "x \<in> elems \<Longrightarrow> dvd2 x x" and s: "x \<in> elems \<Longrightarrow> x \<lhd> x"

ML \<open>
val ctxt = \<^context>;
val on_view =
  schematic ctxt
    "x \<in> ht_magma.elems (ht_monoid.ht_magma \<S>) \<Longrightarrow> ht_drel.dvd2 (ht_monoid.ht_magma \<S>) x x";
val _ = check "cost 26 (1) written as the text says" (stated @{thm ht_c26a.n} aconv on_S);
val _ = check "cost 26 (2) written as the text says" (stated @{thm ht_c26c.n} aconv on_view);
val _ = check "cost 26 (2) written as the text says, its symbol" (stated @{thm ht_c26c.s} aconv on_view);
\<close>

text \<open>(1) with an argument: the assumption c that uses its symbol is checked first, and refused;
  with the symbol's structure written, the text, its term printed without abbreviations
  (\<open>\<inter>\<close> as \<open>inf\<close>, measured)\<close>

context ht_magma
begin
abbreviation hcq where "hcq M \<equiv> ht_cg (hqt (M \<inter> elems))"
end

ML \<open>
fun c26q asms = "concept 'a ht_c26q = \"'a ht_magma\" + N :: \"'a set\" + a5 :: 'a\n  + assumes " ^ asms;
val _ =
  refused \<^theory> "cost 26 (1): the assumption is a name with an argument"
    (String.isPrefix "Notation \"\<diamond>\" cannot be resolved")
    (c26q "q: \"hcq N\" and c: \"a5 \<diamond> a5 = a5\"");
val _ =
  refused \<^theory> "cost 26 (1): the assumption is a name with an argument, the symbol's structure written"
    (fn msg => msg = not_shown "" "q" "ht_cg (hqt (inf N elems))")
    (c26q "q: \"hcq N\" and c: \"a5 \<diamond>\<^bsub>hqt N\<^esub> a5 = a5\"");
\<close>

concept 'a ht_c26q = "'a ht_magma" + N :: "'a set" + a5 :: 'a
  + assumes q: "ht_cg (hqt (inf N elems))" and c: "a5 \<diamond> a5 = a5"

ML \<open>
val _ = check "cost 26 (1) with an argument, written as the text says: its symbol"
  (stated @{thm ht_c26q.c} aconv
    schematic \<^context>
      ("ht_cg.op5 (hqt (ht_c26q.N \<S> \<inter> ht_magma.elems (ht_c26q.ht_magma \<S>))) " ^
       "(ht_c26q.a5 \<S>) (ht_c26q.a5 \<S>) = ht_c26q.a5 \<S>"));
\<close>

text \<open>the other shapes: (3), the third shape of design 6, the whole assumption a symbol that only
  a class 4 assumption written after it brings, which reads as an instance (5.10); (4), a case of
  (1), the whole assumption a name key that no structure here provides and that Isabelle reads
  as an abbreviation of the theory; (5) a vacuous \<open>\<And>\<close> before C K, which design 6 does not
  list.  Each has no class in the header and class 4 stored, so the same comparison refuses it.
  Each written as the text says is accepted, and H1.7 below holds for it\<close>

context ht_host
begin
notation hpw (\<open>\<clubsuit>\<close>)
end

context ht_rel
begin
definition hk4 :: bool where "hk4 = True"
end

abbreviation (input) hk4 :: "'a set \<Rightarrow> bool" where "hk4 M \<equiv> ht_cg (hqt M)"

ML \<open>
val c263 = "concept 'a ht_c263 = a5 :: 'a + assumes ";
val c264 = "concept 'a ht_c264 = \"'a ht_magma\" + N :: \"'a set\" + assumes ";
val c265 = "concept 'a ht_c265 = \"'a ht_magma\" + N :: \"'a set\" + assumes ";
val _ =
  refused \<^theory> "cost 26 (3): a symbol that a later assumption brings, an instance"
    (fn msg => msg = not_shown "" "a" "ht_cg \<clubsuit>\<^bsub>hoF a5\<^esub>")
    (c263 ^ "a: \"\<clubsuit>\" and p: \"ht_host (hoF a5)\"");
val _ =
  refused \<^theory> "cost 26 (4): a name key that Isabelle reads as an abbreviation"
    (fn msg => msg = not_shown "" "q" "ht_cg (hqt N)")
    (c264 ^ "q: \"hk4 N\"");
val _ =
  refused \<^theory> "cost 26 (5): a vacuous \<And>"
    (fn msg => msg = not_shown "" "q" "ht_cg (hqt N)")
    (c265 ^ "q: \"\<And>x :: 'a. ht_cg (hqt N)\"");
\<close>

concept 'a ht_c263 = a5 :: 'a
  + assumes a: "ht_cg \<clubsuit>\<^bsub>hoF a5\<^esub>" and p: "ht_host (hoF a5)"
concept 'a ht_c264 = "'a ht_magma" + N :: "'a set" + assumes q: "ht_cg (hqt N)"
concept 'a ht_c265 = "'a ht_magma" + N :: "'a set" + assumes q: "ht_cg (hqt N)"

ML \<open>
val _ = check "cost 26 (3) written as the text says"
  (stated @{thm ht_c263.a} aconv
    schematic \<^context> "Header_Test.ht_cg (ht_host.hpw (hoF (ht_c263.a5 \<S>)))");
\<close>

text \<open>the text is printed with the table that the refused proposition is read with: in (3) with a
  later structure term that has no own field, the symbol with its structure.  A redex at the
  head is refused, the text giving its normal form; a redex in K is accepted.  In (1) with an
  argument, an own field with a symbol prints by its symbol\<close>

concept 'a ht_pt = pt :: 'a

ML \<open>
val _ =
  refused \<^theory> "cost 26 (3): a later structure term without an own field"
    (fn msg => msg = not_shown "" "a" "ht_cg \<clubsuit>\<^bsub>hoF (ht_pt.pt \<S>)\<^esub>")
    "concept 'a ht_c26y = \"'a ht_pt\" + assumes a: \"\<clubsuit>\" and p: \"ht_host (hoF pt)\"";
val _ =
  refused \<^theory> "cost 26: a redex at the head"
    (fn msg => msg = not_shown "" "d" "ht_drel \<S>")
    "concept 'a ht_c26l = \"'a ht_magma\" + assumes d: \"(\<lambda>s. ht_drel s) \<S>\"";
val _ =
  refused \<^theory> "cost 26 (1): an own field with a symbol in K"
    (fn msg => msg = not_shown "" "q" "ht_cg (hqt (inf (N \<boxplus> N) elems))")
    ("concept 'a ht_c26s = \"'a ht_magma\" + N :: \"'a set\"\n" ^
     "  + op7 :: \"'a set \<Rightarrow> 'a set \<Rightarrow> 'a set\" (infixl \"\<boxplus>\" 70)\n" ^
     "  + assumes q: \"hcq (op7 N N)\"");
\<close>

concept 'a ht_c26y = "'a ht_pt"
  + assumes a: "ht_cg \<clubsuit>\<^bsub>hoF (ht_pt.pt \<S>)\<^esub>" and p: "ht_host (hoF pt)"
concept 'a ht_c26g = "'a ht_magma" + N :: "'a set" + assumes q: "ht_cg ((\<lambda>y. hqt y) N)"
concept 'a ht_c26s = "'a ht_magma" + N :: "'a set"
  + op7 :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set" (infixl \<open>\<boxplus>\<close> 70)
  + assumes q: "ht_cg (hqt (inf (N \<boxplus> N) elems))"

text \<open>a line of 12.2 with an operand, \<open>\<lambda>x0. C (t x0)\<close>, copied as a whole assumption: a redex at
  the head, refused, the text giving the \<open>C K\<close> to write, which reads; the structure written
  reads at once.  w3k is an instance of two concepts on \<open>\<S>\<close>, one of them through a class 2
  assumption.  A line without an operand copies (12.1)\<close>

concept 'a w3b = w3b_c :: "'a set" + assumes w3b_triv: "True"
concept 'a w3g = "'a w3b" + w3g_d :: "'a set" + assumes w3g_triv: "True"
concept 'a w3cm = "'a w3b" + assumes w3cm_triv: "True"
concept_instance (in w3cm) w3k: w3b where w3b_c = "H" (transparent) for H :: "'a set" by -
concept 'a w3both = "'a w3g" + assumes w3both_ax: "w3cm (w3g.w3b \<S>)"
concept 'a w3r2 = "'a w3g" + assumes w3r2_triv: "True"
concept_instance (in w3r2) w3k: w3b where w3b_c = "H \<inter> H" (transparent) for H :: "'a set" by -

ML \<open>
(*the concept name with a, b of class 2 and the assumption q*)
fun w3x name q =
  "concept 'a " ^ name ^ " = \"'a w3g\" + assumes a: \"w3both \<S>\" and b: \"w3r2 \<S>\" and q: \"" ^
    q ^ "\"";
val _ =
  refused \<^theory> "an instance of two concepts on the structure as a whole assumption"
    (fn msg => msg =
      cat_lines
        ["Ambiguous name \"w3k\"",
         "Candidates:",
         "  \<lambda>x0. w3b (w3k\<^bsub>w3cm \<S>\<^esub> x0)  : 'a set \<Rightarrow> bool",
         "  \<lambda>x0. w3b (w3k\<^bsub>w3r2 \<S>\<^esub> x0)  : 'a set \<Rightarrow> bool",
         "Please write one of the above terms",
         "At command \"concept\""])
    (w3x "w3x" "w3k {}");
val _ =
  refused \<^theory> "its first line copied: a redex at the head"
    (fn msg => msg = not_shown "" "q" "w3b (w3k\<^bsub>w3cm \<S>\<^esub> bot)")
    (w3x "w3x" "(\<lambda>x0. w3b (w3k\<^bsub>w3cm \<S>\<^esub> x0)) {}");
(*each declares a concept of its own name, as H1.7 below compares each declaration with the last
  header of its name*)
fun accepted name text =
  (case #1 (run \<^theory> text) of
    NONE => ()
  | SOME msg => check (name ^ ", got:\n" ^ msg) false);
val _ = accepted "the text to write" (w3x "w3xa" "w3b (w3k\<^bsub>w3cm \<S>\<^esub> bot)");
val _ = accepted "the structure written" (w3x "w3xs" "w3k\<^bsub>w3r2 \<S>\<^esub> {}");
\<close>

concept 'a wp1 = wp1_c :: "'a set" + assumes wp1_triv: "True"
concept_instance (in wp1) wsame: wp1 where wp1_c = "wp1.wp1_c \<S>" (transparent) by -

text \<open>the two lines of \<open>wsame \<lbrakk>structure: wp1 hB\<rbrakk>\<close>, copied\<close>

concept 'a w3h1 = "'a wp1" + hB :: "'a list wp1"
  + assumes q: "(wp1 (wp1.wsame hB)) \<lbrakk>structure: wp1 hB\<rbrakk>"
concept 'a w3h2 = "'a wp1" + hB :: "'a list wp1"
  + assumes q: "(wp1 (wp1.wsame \<S>)) \<lbrakk>structure: wp1 hB\<rbrakk>"

ML \<open>
val ctxt = \<^context>;
fun copied name th expected =
  check (name ^ ", got: " ^ Syntax.string_of_term ctxt (stated th))
    (stated th aconv schematic ctxt expected);
val _ = copied "a line without an operand copied" @{thm w3h1.q} "wp1 (wp1.wsame (w3h1.hB \<S>))";
val _ = copied "the other line copied" @{thm w3h2.q} "wp1 (wp1.wsame (w3h2.wp1 \<S>))";
\<close>

text \<open>an instance with an operand as a whole assumption, its type on the head, with a mark after
  it and without: of the class that its check reads, so accepted, and stated as without the type
  (5.10)\<close>

ML \<open>
(*the fact q of the concept of the name with the assumption q, with the type on the head and
  without it: the same, the instance's concept fact; the one with the type declared first, for H1.7
  below*)
fun as_without_type name typed untyped =
  let
    fun ht_q q =
      facts_of \<^theory> name
        ("concept 'a " ^ name ^ " = \"'a ht_magma\" + N :: \"'a set\"\n" ^
         "  + assumes q: \"" ^ q ^ "\"") ["q"];
    val (t, u) = (ht_q typed, ht_q untyped);
    fun fact ctxt =
      schematic ctxt
        ("Header_Test.ht_cg (ht_magma.hpx (" ^ name ^ ".ht_magma \<S>) (" ^ name ^ ".N \<S>))");
  in
    check (name ^ ": with the type on the head as without it, the instance's concept fact, got:\n" ^
        shown t ^ "\nwithout the type:\n" ^ shown u)
      (case (t, u) of
        (Exn.Res (_, ts), Exn.Res (ctxt, us)) =>
          eq_list (op aconv) (ts, us) andalso eq_list (op aconv) (us, [fact ctxt])
      | _ => false)
  end;
val _ =
  as_without_type "ht_tq" "(hpx :: 'a set \<Rightarrow> 'a ht_cg) N \<lbrakk>structure\<rbrakk>"
    "hpx N \<lbrakk>structure\<rbrakk>";
val _ = as_without_type "ht_tr" "(hpx :: 'a set \<Rightarrow> 'a ht_cg) N" "hpx N";
\<close>


section \<open>7. A qualifier, bare and with a structure\<close>

concept 'a ht_ord = le :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a ht_og = "'a ht_magma" + ord: "'a ht_ord"
  + assumes og1: "ht_ord.le ord\<^bsub>\<S>\<^esub> x x" and og2: "ht_ord.le ord x x"

text \<open>a qualifier that the major parent brings\<close>

concept 'a ht_og2 = "'a ht_og" + assumes og3: "ht_ord.le ord x x"

ML \<open>
val ctxt = \<^context>;
val le_ord = schematic ctxt "ht_ord.le (ht_og.ord \<S>) x x";
val _ = check "an own qualifier with the structure" (stated @{thm ht_og.og1} aconv le_ord);
val _ = check "an own qualifier, bare" (stated @{thm ht_og.og2} aconv le_ord);
val _ = check "an inherited qualifier, bare" (stated @{thm ht_og2.og3} aconv le_ord);
\<close>

text \<open>the qualifier of an earlier view in the where clause of a later one, with the structure:
  the pending entry of the table, not the variable\<close>

concept 'a ht_q = o1: "'a ht_rel" + o2: "'a ht_rel" where rel = "ht_rel.rel o1\<^bsub>\<S>\<^esub>"

lemma "ht_rel.rel (ht_q.o2 S) = ht_rel.rel (ht_q.o1 S)" by simp


section \<open>8. Printing in a header (H1.4)\<close>

text \<open>the structure of the header in the lines of a message: its concept, which has no predicate
  yet, by its name, as in its block.  The message is that of a name that the table and Isabelle
  both read, of a type not determined: the inherited field inv and Hilbert_Choice.inv (O10)\<close>

concept 'a ht_grp = elems :: "'a set" + inv :: "'a \<Rightarrow> 'a"

ML \<open>
val _ =
  (case #1 (run \<^theory> "concept 'a ht_inv = \"'a ht_grp\" + assumes d: \"inv x = x\"") of
    SOME msg =>
      check ("the header's structure in a candidate line, got:\n" ^ msg)
        (String.isSubstring "(from \"ht_inv \<S>\")" msg)
  | NONE => check "the header's structure in a candidate line, got no error" false);
\<close>

text \<open>the symbol of an own field printed in the messages of a header: about an assumption,
  about the right side of a where, inside the structure term of an assumption of class 4\<close>

ML \<open>
val _ =
  refused \<^theory> "H1.4: an error about an assumption" (String.isSubstring "x \<circledast> y")
    ("concept 'a ht_pe = pe :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \"\<circledast>\" 70)\n" ^
     "  + assumes a: \"x \<circledast> y \<and> True\"");
val _ =
  refused \<^theory> "H1.4: a where of the wrong type" (String.isSubstring "x \<circledast> y \<circledast> x")
    ("concept 'a ht_pw = pw :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \"\<circledast>\" 70)\n" ^
     "  + r: \"'a ht_rel\" where rel = \"\<lambda>x y. x \<circledast> y \<circledast> x\"");
val _ =
  refused \<^theory> "H1.4: a type error in a structure term of class 4"
    (String.isSubstring "a5 \<circledast> a5")
    ("concept 'a ht_p4 = a5 :: 'a + pe :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \"\<circledast>\" 70)\n" ^
     "  + assumes q: \"ht_cg (hqt (a5 \<circledast> a5))\"");
\<close>


section \<open>7b. The advice for a name meant as a variable\<close>

text \<open>in an assumption, to bind it (12.3): where no candidate fits (O10's inv, an inherited
  field), and in R3 between the marks of one assumption, whose later mark brings the name; in the
  right side of a where, none, as a name is no variable there\<close>

context ht_cg
begin
definition htw :: "'a ht_cg" where "htw = \<S>"
end

ML \<open>
val _ =
  refused \<^theory> "7b: no candidate fits"
    (fn msg =>
      String.isPrefix "The name \"inv\" cannot be resolved: no candidate fits its type" msg andalso
      String.isSuffix
        ("\nIf \"inv\" is meant as a variable, please bind it with \"\<And>inv.\" or use another name" ^
         "\nAt command \"concept\"") msg)
    "concept 'a ht_o10 = \"'a ht_grp\" + assumes d: \"inv (inv x) = (x::nat)\"";
val _ =
  refused \<^theory> "7b: R3"
    (fn msg => msg =
      cat_lines
        ["The name \"htw\" cannot be resolved inside \"ht_cg htw\"",
         "Please write its structure: \"htw\<^bsub>G\<^esub>\"; " ^
          "or if \"htw\" is meant as a variable, please bind it with \"\<And>htw.\" or use another name",
         "At command \"concept\""])
    ("concept 'a ht_r3 = \"'a ht_magma\"\n" ^
     "  + assumes h: \"\<And>G. ht_cg htw \<lbrakk>structure\<rbrakk> \<Longrightarrow> ht_cg G \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\"");
val _ =
  refused \<^theory> "7b: a where"
    (fn msg =>
      String.isPrefix "The name \"inv\" cannot be resolved: no candidate fits its type" msg andalso
      not (String.isSubstring "meant as a variable" msg))
    "concept 'a ht_wv = \"'a ht_grp\" + r: \"'a ht_rel\" where rel = \"\<lambda>x y. inv (0::nat) = 1\"";
\<close>


section \<open>7c. Cost 27 (O8): a structure of unknown type in a header\<close>

text \<open>the by-type reading does not reach the concept whose header is read, which is not stored
  yet; in its block the same text reads by its type.  In the header, the structure annotated with
  the concept's type reads (its owner, 6.3.9)\<close>

ML \<open>
val _ =
  refused \<^theory> "cost 27: in the header"
    (fn msg => msg =
      "Notation \"\<circledcirc>\<^bsub>G\<^esub>\" cannot be resolved: the type of \"G\" is not determined\n" ^
      "Please annotate \"G\" with its type\nAt command \"concept\"")
    ("concept 'a ht_c27 = pe7 :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \"\<circledcirc>\" 70)\n" ^
     "  + assumes h: \"\<And>G. x \<circledcirc>\<^bsub>G\<^esub> y = x\"");
\<close>

concept 'a ht_c27 = pe7 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<circledcirc>\<close> 70)
  + assumes h: "\<And>G :: 'a ht_c27. x \<circledcirc>\<^bsub>G\<^esub> y = x"

ML \<open>
val ctxt = \<^context>;
val _ =
  check ("cost 27: in the header, the structure annotated, got: " ^
      Syntax.string_of_term ctxt (stated @{thm ht_c27.h}))
    (stated @{thm ht_c27.h} aconv schematic ctxt "ht_c27.pe7 G x y = x");
\<close>

context ht_c27
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "cost 27: in the block"
  (Term.aconv_untyped
    (Syntax.read_term ctxt "\<And>G. x \<circledcirc>\<^bsub>G\<^esub> y = x",
     Syntax.read_term ctxt "\<And>G. ht_c27.pe7 G x y = x"));
\<close>
end

text \<open>a structure whose type is a type variable has a known type, which is no concept type
  (5.4): R2.2's text, not the reading of R2.3\<close>

ML \<open>
val ctxt =
  #2 (Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a\<close>, NoSyn)] \<^context>);
val got =
  (case Exn.result (fn () => Syntax.read_term ctxt "x \<circledcirc>\<^bsub>G\<^esub> y = x") () of
    Exn.Res _ => "(none)"
  | Exn.Exn exn => Protocol_Message.clean_output (Runtime.exn_message exn));
val _ =
  check ("a structure of a type variable, got: " ^ got)
    (got =
      "Notation \"\<circledcirc>\<^bsub>G\<^esub>\" cannot be resolved: " ^
      "no concept with the type \"'a\" of \"G\" provides \"\<circledcirc>\"");
\<close>


section \<open>9. The short name of a concept that is also a name (12.3)\<close>

concept 'a ht_abel = ab_e :: "'a set"

context ht_magma
begin
definition ht_abel :: bool where "ht_abel = (elems = {})"
end

ML \<open>
(*the head is found through a type written on it (5.10)*)
val _ =
  [("", "ht_abel \<S>"), (", a type on its head", "(ht_abel :: 'a ht_abel \<Rightarrow> bool) \<S>")]
  |> List.app (fn (what, ab) =>
    refused \<^theory> ("12.3: a concept that is also a name, at the head of an assumption" ^ what)
      (fn msg => msg =
        cat_lines
          ["The assumption \"ab\" applies \"ht_abel\" to \"\<S>\", but \"ht_abel\" is both a concept " ^
            "and a name in concept \"ht_magma\". Please write \"Header_Test.ht_abel \<S>\" for the concept",
           "At command \"concept\""])
      ("concept 'a ht_ab9 = \"'a ht_magma\" + assumes ab: \"" ^ ab ^ "\""));
\<close>


section \<open>6. The table that a header is read with is the table of its concept (H1.7)\<close>

text \<open>last, for every concept that a command above declares, those of the texts run included:
  the entries but their identities\<close>

ML \<open>
fun same_entry (e1: Concept_Notation.entry, e2: Concept_Notation.entry) =
  #key e1 = #key e2 andalso #term e1 aconv #term e2 andalso #pattern e1 = #pattern e2 andalso
  #category e1 = #category e2 andalso #concept e1 = #concept e2;
val _ = check "H1.7: declarations seen" (not (null (! declared_tables)));
val _ =
  ! declared_tables |> List.app (fn (name, stored) =>
    check ("H1.7: the table of the header of " ^ quote name)
      (case AList.lookup (op =) (! header_tables) name of
        SOME read => eq_list same_entry (read, stored)
      | NONE => false));
\<close>

end
