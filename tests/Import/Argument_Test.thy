(*test of the arguments of declarations, which go with the copy of their rule (step 1 of
  ai-artifacts/CONCEPT_IMPORT_ARGUMENT_MORPHISM_PLAN.md, its tests 1 to 16, 3b and 6b; concept B2,
  2026-12-23)*)
theory Argument_Test
  imports Concept.Concept
begin

text \<open>Every case is written to argument_test.out in this directory; the check at the end fails
  the theory where a case is wrong.  The test attributes record their arguments, as they read
  them, with the theorem that they are applied to.\<close>

ML \<open>
structure ATest =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "argument_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);

fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

(*printed with the uncheck phase of Isabelle alone, which contracts abbreviations, so that the
  notation of a library does not change what a check reads*)
fun shown_term ctxt t =
  Syntax.unparse_term (Config.put show_types false ctxt)
    (singleton (Proof_Context.standard_term_uncheck ctxt) t)
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of;

fun shown ctxt th = shown_term ctxt (Thm.prop_of th);

(*a type with its variables by their indexes*)
fun raw_typ (Type (c, [])) = Long_Name.base_name c
  | raw_typ (Type (c, Ts)) = "(" ^ commas (map raw_typ Ts) ^ ") " ^ Long_Name.base_name c
  | raw_typ (TFree (a, _)) = a
  | raw_typ (TVar ((a, i), _)) = "?" ^ a ^ "." ^ string_of_int i;

(*the variables of a term with their indexes and types*)
fun raw_vars t =
  map (fn ((x, i), T) => "?" ^ x ^ "." ^ string_of_int i ^ " :: " ^ raw_typ T)
      (rev (Term.add_vars t [])) @
    map (raw_typ o TVar) (rev (Term.add_tvars t []))
  |> commas;

(*whether the variables of a value, term and type variables, are variables of a proposition, by
  name, index and type; with some, only those of these names*)
fun in_variables_of names prop value =
  let
    val kept = (case names of NONE => K true | SOME xs => fn ((x, _), _) => member (op =) xs x);
  in
    subset (op =) (filter kept (Term.add_vars value []), Term.add_vars prop []) andalso
    subset (op =) (Term.add_tvars value [], Term.add_tvars prop [])
  end;

(*what the test attributes record: the attribute, the proposition of the theorem that it is
  applied to, and its argument (a type as TYPE, a theorem as its proposition, the result of
  arg_outer as its proposition or False where the list fails)*)
structure Records = Generic_Data
(
  type T = (string * term * term) list;
  val empty = [];
  val merge =
    Library.merge (fn ((a, t, u), (b, t', u')) => a = b andalso t aconv t' andalso u aconv u');
);

fun record name th value = Records.map (cons (name, Thm.prop_of th, value));

(*the arguments that an attribute has recorded on a proposition, each once, the first first*)
fun recorded context name prop =
  Records.get context
  |> map_filter (fn (a, t, u) => if a = name andalso t aconv prop then SOME u else NONE)
  |> distinct (op aconv) |> rev;

(*those on a theorem, as shown*)
fun args ctxt name th =
  let
    val shown_args = map (shown_term ctxt) (recorded (Context.Proof ctxt) name (Thm.prop_of th));
    val _ = out ("  " ^ name ^ " on " ^ shown ctxt th ^ ": " ^ commas shown_args);
  in shown_args end;

(*those that a proof has recorded, not its theory*)
fun proof_args ctxt name th =
  let
    val in_theory = Records.get (Context.Theory (Proof_Context.theory_of ctxt));
    val shown_args =
      Records.get (Context.Proof ctxt)
      |> take (length (Records.get (Context.Proof ctxt)) - length in_theory)
      |> map_filter (fn (a, t, u) =>
          if a = name andalso t aconv Thm.prop_of th then SOME (shown_term ctxt u) else NONE)
      |> distinct (op =);
    val _ = out ("  " ^ name ^ " on " ^ shown ctxt th ^ " in the proof: " ^ commas shown_args);
  in shown_args end;

(*a site by its name without the theory and the constants that its path names*)
fun site ctxt name =
  find_first (fn full =>
      let val base = hd (space_explode " " full)
      in Long_Name.implode (tl (Long_Name.explode base)) = name orelse base = name end)
    (Concept_Import.site_names (Proof_Context.theory_of ctxt));

fun has_const c th = Term.exists_Const (fn (c', _) => Long_Name.base_name c' = c) (Thm.prop_of th);

(*the copies that a site holds with the constant c in them*)
fun held ctxt name c =
  (case site ctxt name of
    SOME full =>
      Concept_Import.copies_at (Proof_Context.theory_of ctxt) full |> map #copy
      |> filter (has_const c)
  | NONE => []);

(*the one such copy, with the premises asked for*)
fun the_held ctxt name c nprems =
  (case filter (fn th => Thm.nprems_of th = nprems) (held ctxt name c) of
    [th] => th
  | ths => error ("held " ^ name ^ " " ^ c ^ ": " ^ string_of_int (length ths) ^ " copies"));

(*the notes of a concept made at a site, of a rule with the constant c in it and with nprems
  premises*)
fun made_notes ctxt concept c nprems =
  let val thy = Proof_Context.theory_of ctxt in
    Concept_Import.notes_of thy (Sign.intern_const thy concept)
    |> filter (fn {rule, origin, ...} =>
        is_some origin andalso has_const c rule andalso Thm.nprems_of rule = nprems)
  end;

(*the values of the tokens of a source, nested sources included: terms, types as TYPE,
  theorems as their propositions*)
fun values_of src =
  src |> maps (fn tok =>
    (case Token.get_value tok of
      SOME (Token.Term t) => [t]
    | SOME (Token.Typ T) => [Logic.mk_type T]
    | SOME (Token.Fact (_, ths)) => map Thm.prop_of ths
    | SOME (Token.Source src') => values_of src'
    | _ => []));

(*the values of the sources of an attribute on a note*)
fun note_values attribute ({sources, ...}: Concept_Import.note) =
  sources
  |> filter (fn src => Long_Name.base_name (#1 (Token.name_of_src src)) = attribute)
  |> maps values_of;

(*a theory of these commands on the parents*)
fun theory_of_text name parents text =
  let
    val thy = Theory.begin_theory (name, Position.none) parents;
    fun run [] st = st
      | run (tr :: trs) st =
          (case Toplevel.command_errors tr st of
            ([], SOME st') => run trs st'
          | (errs, _) => error (cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs)));
  in
    Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text
    |> (fn trs => run trs (Toplevel.make_state (SOME (Context.Theory thy))))
    |> Toplevel.theory_of |> Theory.end_theory
  end;

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("argument_test: " ^ commas (rev (! failures))));

end
\<close>

text \<open>a term is read as a pattern, as cong reads its relation, so that it may have schematic
  variables\<close>

attribute_setup arg_term =
  \<open>Args.term_pattern >> (fn t =>
    Thm.declaration_attribute (fn th => ATest.record "arg_term" th t))\<close>
  "recording its term with the theorem"

attribute_setup arg_term_h =
  \<open>Args.term_pattern >> (fn t =>
    Thm.declaration_attribute (fn th => ATest.record "arg_term_h" th t))\<close>
  "recording its term with the theorem, with a handler"

attribute_setup arg_typ =
  \<open>Args.typ >> (fn T =>
    Thm.declaration_attribute (fn th => ATest.record "arg_typ" th (Logic.mk_type T)))\<close>
  "recording its type with the theorem"

attribute_setup arg_thm =
  \<open>Attrib.thm >> (fn th' =>
    Thm.declaration_attribute (fn th => ATest.record "arg_thm" th (Thm.prop_of th')))\<close>
  "recording its theorem with the theorem"

text \<open>arg_outer applies its list to the theorem, as concept_attribute applies its list, and
  records the result; it keeps what the list declares, and only that, the theorem as it is\<close>

attribute_setup arg_outer =
  \<open>Attrib.attribs >> (fn srcs => fn (context, th) =>
    let
      val atts = map (Attrib.attribute (Context.proof_of context)) srcs;
      val (result, context') =
        \<^try>\<open>fold (uncurry o Thm.apply_attribute) atts (th, context) |>> Thm.prop_of
          catch _ => (\<^prop>\<open>False\<close>, context)\<close>;
    in (SOME (ATest.record "arg_outer" th result context'), NONE) end)\<close>
  "applying its attributes to the theorem, recording the result"

setup \<open>
  Context.theory_map
    (Concept_Import.add_handler "arg_term_h"
      {needed = K (K true), declare = Concept_Import.apply_attribute, gathered = false,
       part = K (K []), rules = K (K []), matches_own_premise = K (K false),
       known_by = fn _ => fn th => [Thm.full_prop_of th],
       tools = ["arg_term_h"],
       at_own = Concept_Import.Itself, at_sites = true, deletion_where_added = false,
       pruned_on_hold = false})
\<close>


section \<open>Sites\<close>

concept 'a pm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

definition pf :: "'a pm \<Rightarrow> 'a \<Rightarrow> 'a"
  where "pf M x = pm.mult M x x"

axiomatization tag1 tag2 tag3 tag3s tag3t tag4 tag5 tag5t tag6 tag8 tag9 tag10a tag10b tag10c
    tag10d tag10e tag11 tag12 tag16a tag16b :: "'a \<Rightarrow> bool"
  and tag5o :: "'a \<Rightarrow> 'b \<Rightarrow> bool"

text \<open>carrier not marked transparent: a premise x \<in> carrier stays x \<in> pm.carrier zq, under which
  the equation of rewrites holds\<close>

concept_instance zq: pm
  where carrier = "{0..} :: int set"  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites c: "x \<in> pm.carrier zq \<Longrightarrow> pf zq x = 2 * x"
  sorry

text \<open>a parameter x, of the name of the variable x of rules\<close>

concept_instance zc: pm
  where carrier = "{x..} :: int set" (transparent)  mult = "(+)" (transparent)  one = "x" (transparent)
  if nonneg: "0 \<le> x"
  for x :: int
  sorry

text \<open>polymorphic in 'b, of the name of a type variable of a rule\<close>

concept_instance lpb: pm
  where carrier = "{[]} :: 'b list set" (transparent)  mult = "(@)" (transparent)  one = "[]" (transparent)
  sorry

text \<open>a view, and an instance of the concept that has it\<close>

concept 'a pre = carrier :: "'a set" + rel :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + u :: 'a
  + a: "'a pm" where carrier = carrier  mult = rel  one = u

concept_instance zp: pre
  where carrier = "UNIV :: int set" (transparent)  rel = "(+)" (transparent)  u = "0" (transparent)
  sorry

text \<open>an instance in a concept\<close>

concept_instance (in pm) sub: pm
  where carrier = H (transparent)  mult = "pm.mult \<S>" (transparent)  one = "pm.one \<S>" (transparent)
  if one_h: "pm.one \<S> \<in> H"
  for H :: "'a set"
  sorry


section \<open>1, 2, 3, 11: at instances\<close>

lemma (in pm) t1 [concept_export, arg_term "mult"]: "tag1 (pm.mult \<S>)"
  sorry

lemma (in pm) t2 [concept_export, arg_term "one"]: "tag2 (pm.one \<S>)"
  sorry

lemma (in pm) t3 [concept_export, arg_term "pm.mult \<S> ?x (pm.one \<S>)"]:
  "x \<in> pm.carrier \<S> \<Longrightarrow> tag3 (pm.mult \<S> x (pm.one \<S>))"
  sorry

lemma (in pm) t3t [concept_export, arg_typ "'b"]:
  "(y::'b) \<in> B \<Longrightarrow> x \<in> pm.carrier \<S> \<Longrightarrow> tag3t (pm.mult \<S> x x)"
  sorry

lemma (in pm) t11 [concept_export, arg_typ "'a"]: "tag11 (pm.one \<S>)"
  sorry

ML \<open>
val ctxt = \<^context>;
val _ = ATest.check "1. zq: the term in the writing of the site"
  (ATest.args ctxt "arg_term" @{thm zq.t1} = ["(+)"]);
val _ = ATest.check "2. zc: the term is the parameter variable of the copy"
  (case ATest.recorded (Context.Proof ctxt) "arg_term" (Thm.prop_of @{thm zc.t2}) of
    [v as Var _] =>
      (ATest.out ("  zc.t2: " ^ ATest.shown ctxt @{thm zc.t2} ^ "; the term " ^
         ATest.raw_vars v ^ "; in the copy " ^ ATest.raw_vars (Thm.prop_of @{thm zc.t2}));
       Term.exists_subterm (fn t => t = v) (Thm.major_prem_of @{thm zc.t2}))
  | _ => false);
val _ = ATest.check "3. zc: the variable written in the argument is the rule's, which keeps its name"
  (ATest.args ctxt "arg_term" @{thm zc.t3} = ["?x + ?xa"] andalso
    forall (ATest.in_variables_of NONE (Thm.prop_of @{thm zc.t3}))
      (ATest.recorded (Context.Proof ctxt) "arg_term" (Thm.prop_of @{thm zc.t3})));
val _ = ATest.check "3. lpb: the type variable of the rule keeps its name, that of the site gives way"
  (case ATest.recorded (Context.Proof ctxt) "arg_typ" (Thm.prop_of @{thm lpb.t3t}) of
    [v] =>
      (ATest.out ("  lpb.t3t: " ^ ATest.shown ctxt @{thm lpb.t3t} ^ "; the type " ^
         ATest.raw_vars v);
       (case Logic.dest_type v of
         TVar (("'b", _), _) => ATest.in_variables_of NONE (Thm.prop_of @{thm lpb.t3t}) v
       | _ => false))
  | _ => false);
val _ = ATest.check "11. zq: the type of the site"
  (map Logic.dest_type (ATest.recorded (Context.Proof ctxt) "arg_typ" (Thm.prop_of @{thm zq.t11}))
    = [\<^typ>\<open>int\<close>]);
\<close>


section \<open>3b: the values are stored in the variables of the stored rule\<close>

text \<open>a value with the structure and a variable written ?x, read where the block stores the rule
  and in the note of the import; a value of a header assumption in header_assumes, and at an
  instance\<close>

lemma (in pm) t3s [arg_term "pm.mult \<S> ?x (pm.one \<S>)"]:
  "x \<in> pm.carrier \<S> \<Longrightarrow> tag3s (pm.mult \<S> x (pm.one \<S>))"
  sorry

consts tagh :: "'a \<Rightarrow> bool"

concept 'a hx = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool" + e :: 'a
  + assumes hx_e [concept_export, arg_term "rx e ?y"]: "tagh (rx e)"

concept_instance hxi: hx
  where carrier = "UNIV :: nat set" (transparent)  rx = "(\<le>)" (transparent)  e = "0" (transparent)
  sorry

ML \<open>
val ctxt = \<^context>;
val stored = @{thm pm.t3s};
val at_store = ATest.recorded (Context.Proof ctxt) "arg_term" (Thm.prop_of stored);
val _ = ATest.out ("  pm.t3s: " ^ ATest.raw_vars (Thm.prop_of stored) ^ "; recorded at the store: " ^
  space_implode "; " (map ATest.raw_vars at_store));
val _ = ATest.check "3b. read where the block stores the rule: in the variables of the rule"
  (not (null at_store) andalso forall (ATest.in_variables_of NONE (Thm.prop_of stored)) at_store);
val in_note =
  Concept_Import.notes_of \<^theory> \<^type_name>\<open>pm\<close>
  |> filter (fn {rule, origin, ...} => is_none origin andalso Thm.eq_thm_prop (rule, stored))
  |> map (fn note => (#rule note, ATest.note_values "arg_term" note));
val _ = ATest.out ("  the note of pm.t3s: " ^
  space_implode "; " (maps (map ATest.raw_vars o #2) in_note));
val _ = ATest.check "3b. in the note of the import: in the variables of the rule"
  (case in_note of
    [(rule, values as _ :: _)] => forall (ATest.in_variables_of NONE (Thm.prop_of rule)) values
  | _ => false);
val header =
  Concept_Package.header_assumes \<^theory> \<^type_name>\<open>hx\<close>
  |> maps (fn (_, thms) => thms)
  |> maps (fn (ths, srcs) => map (rpair srcs) ths);
val header_values =
  header |> maps (fn (th, srcs) =>
    srcs |> filter (fn src => Long_Name.base_name (#1 (Token.name_of_src src)) = "arg_term")
    |> maps ATest.values_of |> map (pair th));
val _ = ATest.out ("  header_assumes of hx: " ^ space_implode "; " (map (fn (th, v) =>
  ATest.raw_vars (Thm.prop_of th) ^ " | " ^ ATest.raw_vars v) header_values));
val _ = ATest.check "3b. a header assumption: the structure variable and the type variables of the rule"
  (length header_values = 1 andalso
    forall (fn (th, v) => ATest.in_variables_of (SOME ["\<S>"]) (Thm.prop_of th) v) header_values);
val _ = ATest.check "3b. a header assumption at an instance: the instance's terms"
  (ATest.args ctxt "arg_term" @{thm hxi.hx_e} = ["0 \<le> ?y"]);
\<close>


section \<open>4: at a view\<close>

lemma (in pm) t4 [concept_export, arg_term "mult"]: "tag4 (pm.mult \<S>)"
  sorry

ML \<open>
val ctxt = \<^context>;
val notes4 = ATest.made_notes ctxt "pre" "tag4" 1;
val _ = ATest.check "4. the note of the host: the term on the host's variable"
  (case notes4 of
    [note as {rule, ...}] =>
      (case ATest.note_values "arg_term" note of
        [v] =>
          (ATest.out ("  " ^ ATest.shown ctxt rule ^ ": " ^ ATest.shown_term ctxt v);
           ATest.shown_term ctxt v = "pre.rel ?\<S>" andalso
             ATest.in_variables_of NONE (Thm.prop_of rule) v)
      | _ => false)
  | _ => false);
val _ = ATest.check "4. zp, an instance of the host: the instance's value"
  (ATest.args ctxt "arg_term" (ATest.the_held ctxt "zp" "tag4" 0) = ["(+)"]);
\<close>


section \<open>5: at an instance in a concept, and through the note of the host\<close>

lemma (in pm) t5 [concept_export, arg_term "mult"]: "tag5 (pm.mult \<S>)"
  sorry

lemma (in pm) t5o [concept_export]: "tag5o (pm.one \<S>) (pm.carrier \<S>)"
  sorry

lemma (in pm) t5t [concept_export, arg_thm t5o]: "tag5t (pm.mult \<S>)"
  sorry

ML \<open>
val ctxt = \<^context>;
val _ = ATest.check "5. the note of the host: the term on the host's variable"
  (case ATest.made_notes ctxt "pm" "tag5" 2 of
    [note as {rule, ...}] =>
      (case ATest.note_values "arg_term" note of
        [v] =>
          (ATest.out ("  " ^ ATest.shown ctxt rule ^ ": " ^ ATest.shown_term ctxt v);
           ATest.shown_term ctxt v = "pm.mult ?S" andalso
             ATest.in_variables_of NONE (Thm.prop_of rule) v)
      | _ => false)
  | _ => false);
val _ = ATest.check "5. zq, read through the note of the host: the instance's value"
  (ATest.args ctxt "arg_term" (ATest.the_held ctxt "zq" "tag5" 1) = ["(+)"]);
val _ = ATest.check "5. the note of the host: the theorem in its form for the host, that of its own note there"
  (case (ATest.made_notes ctxt "pm" "tag5t" 2, ATest.made_notes ctxt "pm" "tag5o" 2) of
    ([note], [{rule, ...}]) =>
      (case ATest.note_values "arg_thm" note of
        [v] =>
          (ATest.out ("  the theorem: " ^ ATest.shown_term ctxt v ^ "; the note of tag5o: " ^
             ATest.shown ctxt rule);
           Pattern.equiv \<^theory> (v, Thm.prop_of rule))
      | _ => false)
  | _ => false);
val _ = ATest.check "5. zq, read through the note of the host: the theorem is that fact's copy there"
  (case ATest.recorded (Context.Proof ctxt) "arg_thm" (Thm.prop_of (ATest.the_held ctxt "zq" "tag5t" 1)) of
    [v] =>
      let val copy = Proof_Context.get_thm ctxt "zq.pm.sub.pm.t5o" in
        ATest.out ("  the theorem: " ^ ATest.shown_term ctxt v ^ "; the copy: " ^ ATest.shown ctxt copy);
        Pattern.equiv \<^theory> (v, Thm.prop_of copy)
      end
  | _ => false);
(*at the instance in the concept the site's own declaration takes the copy, not the form for
  the host (2.4)*)
val _ = ATest.check "5. sub, the instance in the concept: the theorem is that fact's copy there"
  (case ATest.recorded (Context.Proof ctxt) "arg_thm" (Thm.prop_of (ATest.the_held ctxt "pm.sub" "tag5t" 1)) of
    [v] =>
      let val copy = Proof_Context.get_thm ctxt "pm.sub.pm.t5o" in
        ATest.out ("  the theorem: " ^ ATest.shown_term ctxt v ^ "; the copy: " ^ ATest.shown ctxt copy);
        Pattern.equiv \<^theory> (v, Thm.prop_of copy)
      end
  | _ => false);
\<close>


section \<open>6, 6b: use_concept\<close>

lemma (in pm) t6 [concept_export, arg_term "mult"]: "tag6 (pm.mult \<S>)"
  sorry

lemma True
proof -
  fix H :: "int set"
  use_concept K: "pm (pm.sub zq H)" sorry
  ML_val \<open>
    val _ = ATest.check "6. use_concept K: in the proof, in its writing"
      (distinct (op =) (maps (ATest.proof_args \<^context> "arg_term") @{thms K.t6}) = ["(+)"]);
  \<close>
  show ?thesis ..
qed

text \<open>The source of cq6 b at its major parent is zq6 0 by an equation under the premise concept
  (cq6 b), which a search proves only where the fact of the call has been taken apart (as in
  Import_Test, use_concept where a rule needs a search).  The rule needs no search; its argument
  does, so its pass starts the first search of the call, and the copy is made again\<close>

consts qc6 :: "bool \<Rightarrow> bool"  tag6b :: "'a \<Rightarrow> bool"

concept 'a sq6 = carrier :: "'a set" + one :: 'a
concept 'a gq6 = "'a sq6" + inv :: "'a \<Rightarrow> 'a"
concept_instance zq6: sq6 where carrier = "UNIV :: int set" (transparent)  one = "n + 1" (transparent) for n :: int by -
concept_instance cq6: "int gq6" where sq6 = "zq6 0" (transparent)  inv = "uminus" (transparent) if c: "qc6 b" for b :: bool
  sorry

lemma (in sq6) t6b [concept_export, arg_term "sq6.one \<S>"]: "tag6b (0::nat)"
  sorry

lemma True
proof -
  use_concept K6: "gq6 (cq6 True)" sorry
  ML_val \<open>
    val _ = ATest.check "6b. use_concept on a closed fact, the argument alone needs a search"
      (ATest.proof_args \<^context> "arg_term" @{thm K6.t6b} = ["0 + 1"]);
  \<close>
  show ?thesis ..
qed


section \<open>7, 8: a declaration with a handler\<close>

concept 'a mon7 = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a grp7 = "'a mon7" + inv :: "'a \<Rightarrow> 'a"
concept ('a, 'b) mhom7 = MA: "'a mon7" + MB: "'b mon7" + f :: "'a \<Rightarrow> 'b"
concept ('a, 'b) ghom7 = "('a, 'b) mhom7" + GA: "'a grp7" where mon7 = MA
  + GB: "'b grp7" where mon7 = MB

axiomatization units7 :: "'a mon7 \<Rightarrow> 'a set"
  and tag7 :: "'a set \<Rightarrow> bool"

text \<open>at the concept's own structure variable the term is rewritten by the concept's equation, as
  the rule is\<close>

lemma (in ghom7) t7 [arg_term_h "units7 (grp7.mon7 (ghom7.GA \<S>))"]:
  "tag7 (units7 (grp7.mon7 (ghom7.GA \<S>)))"
  sorry

text \<open>a note that is not marked, which the handler declares at a site\<close>

lemma (in pm) t8 [arg_term_h "mult"]: "tag8 (pm.mult \<S>)"
  sorry

ML \<open>
val ctxt = \<^context>;
val own =
  Concept_Import.copies_at_own \<^theory> \<^type_name>\<open>ghom7\<close> |> map #copy
  |> filter (ATest.has_const "tag7");
val _ = ATest.check "7. at the concept's own structure variable: the term rewritten"
  (case own of
    [th] => ATest.args ctxt "arg_term_h" th = ["units7 (mhom7.MA (ghom7.mhom7 ?\<S>))"]
  | _ => false);
val _ = ATest.check "8. a note not marked, declared by the handler at zq: the site's term"
  (ATest.args ctxt "arg_term_h" (ATest.the_held ctxt "zq" "tag8" 0) = ["(+)"]);
\<close>


section \<open>9: an equation of rewrites under a premise of the rule\<close>

lemma (in pm) t9 [concept_export, arg_term "pf \<S> ?x"]: "x \<in> pm.carrier \<S> \<Longrightarrow> tag9 x"
  sorry

ML \<open>
val _ = ATest.check "9. zq: rewritten as the conclusion is, under the premise"
  (ATest.args \<^context> "arg_term" @{thm zq.t9} = ["2 * ?x"]);
\<close>


section \<open>10: theorems\<close>

consts tagq :: "'a \<Rightarrow> bool"

concept 'a qq = carrier :: "'a set"

lemma qq_glob: "qq Q \<Longrightarrow> tagq Q"
  sorry

lemma (in pm) pm_one_mem: "pm.one \<S> \<in> pm.carrier \<S>"
  sorry

lemma pm_glob: "pm M \<Longrightarrow> pm.one M \<in> pm.carrier M"
  sorry

lemma (in pm) t10a [concept_export, arg_thm pm_one_mem]: "tag10a \<S>"
  sorry

lemma (in pm) t10b [concept_export, arg_thm pm_glob]: "tag10b \<S>"
  sorry

lemma (in pm) t10c [concept_export, arg_thm refl]: "tag10c \<S>"
  sorry

lemma (in pm) t10d [concept_export, arg_thm qq_glob]: "tag10d \<S>"
  sorry

text \<open>OF in an inner list meets the fact in the writing of the copy: at zq the premise of the copy
  is 0 \<in> pm.carrier zq\<close>

lemma (in pm) t10e [concept_export, arg_outer [OF pm_one_mem]]:
  "pm.one \<S> \<in> pm.carrier \<S> \<Longrightarrow> tag10e \<S>"
  sorry

ML \<open>
val ctxt = \<^context>;
val thm_args = ATest.recorded (Context.Proof ctxt) "arg_thm" o Thm.prop_of;
val _ = ATest.out ("  pm_one_mem[of_concept \"pm zq\"]: " ^
  ATest.shown ctxt @{thm pm.pm_one_mem[of_concept "pm zq"]});
val _ = ATest.check "10. a fact at the block's structure: its copy at zq"
  (ATest.args ctxt "arg_thm" @{thm zq.t10a} = [ATest.shown ctxt @{thm pm.pm_one_mem[of_concept "pm zq"]}]
    andalso thm_args @{thm zq.t10a} = [Thm.prop_of @{thm pm.pm_one_mem[of_concept "pm zq"]}]);
val _ = ATest.check "10. a global form that the structure fills: its copy at zq"
  (ATest.args ctxt "arg_thm" @{thm zq.t10b} = [ATest.shown ctxt @{thm pm_glob[of_concept "pm zq"]}]);
val _ = ATest.check "10. refl: as it is"
  (thm_args @{thm zq.t10c} = [Thm.prop_of @{thm refl}]);
val _ = ATest.check "10. a rule of a concept that the fact does not fill: as it is"
  (thm_args @{thm zq.t10d} = [Thm.prop_of @{thm qq_glob}]);
val _ = ATest.check "10. OF in an inner list at a site that rewrites: it succeeds"
  (ATest.args ctxt "arg_outer" @{thm zq.t10e} = ["tag10e zq"]);
\<close>


section \<open>12: a list inside an argument\<close>

lemma (in pm) t12 [concept_export, arg_outer [arg_term "mult"]]: "tag12 (pm.mult \<S>)"
  sorry

ML \<open>
val _ = ATest.check "12. zq: the inner term is the site's"
  (ATest.args \<^context> "arg_term" @{thm zq.t12} = ["(+)"]);
\<close>


section \<open>14: a cong rule at a view\<close>

concept 'a cg = carrier :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + qr :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes qr_refl [cong "cg.qr \<S>"]: "qr x x"
    and qr_trans [trans]: "qr x y \<Longrightarrow> qr y z \<Longrightarrow> qr x z"

lemma (in cg) op_cong [cong "cg.qr \<S>"]:
  "cg.qr \<S> x x' \<Longrightarrow> cg.qr \<S> y y' \<Longrightarrow> cg.qr \<S> (cg.op \<S> x y) (cg.op \<S> x' y')"
  sorry

concept 'a hg = carrier :: "'a set" + hop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + hr :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + v: "'a cg" where carrier = carrier  op = hop  qr = hr

ML \<open>
val ctxt = \<^context>;
val _ = ATest.check "14. the note of the host: the relation on the host's variable"
  (case ATest.made_notes ctxt "hg" "hop" 3 of
    [note as {rule, ...}] =>
      (case ATest.note_values "cong" note of
        [v] =>
          (ATest.out ("  " ^ ATest.shown ctxt rule ^ ": " ^ ATest.shown_term ctxt v);
           ATest.shown_term ctxt v = "hg.hr ?\<S>" andalso
             ATest.in_variables_of NONE (Thm.prop_of rule) v)
      | _ => false)
  | notes => (ATest.out ("  notes: " ^ string_of_int (length notes)); false));
\<close>


section \<open>15: an equation that comes back inside its own result\<close>

axiomatization lqd :: "'a \<Rightarrow> nat" and lqk :: "nat \<Rightarrow> nat" and tag15 tag15b :: "'a \<Rightarrow> bool"

concept 'a lq = carrier :: "'a set"

concept_instance lqr: lq where carrier = "UNIV :: nat set" (transparent)
  rewrites "lqd lqr = lqk (lqd lqr)"
  sorry

lemma (in lq) t15 [concept_export, arg_term "lqd \<S>"]: "tag15 (lqd \<S>)"
  sorry

lemma (in lq) t15b [concept_export, arg_term "lqd \<S>"]: "tag15b (lq.carrier \<S>)"
  sorry

ML \<open>
val ctxt = \<^context>;
val _ = ATest.check "15. the copy as filled, the term as instantiated"
  (ATest.shown ctxt @{thm lqr.t15} = "tag15 (lqd lqr)" andalso
    ATest.args ctxt "arg_term" @{thm lqr.t15} = ["lqd lqr"]);
val _ = ATest.check "15. the pass of the term fails alone: the copy rewritten, the term as instantiated"
  (ATest.shown ctxt @{thm lqr.t15b} = "tag15b UNIV" andalso
    ATest.args ctxt "arg_term" @{thm lqr.t15b} = ["lqd lqr"]);
\<close>


section \<open>16: two theories that do not import each other, and their merge\<close>

text \<open>Each side has a note made at the view a of pre, with the source carried; the second
  declares an instance of pre, which the merge takes through the note of the first\<close>

ML \<open>
val base16 = \<^theory>;
val side_a =
  ATest.theory_of_text "Argument_Test_A" [base16]
    "lemma (in pm) t16a [concept_export, arg_term \"mult\"]: \"tag16a (pm.mult \<S>)\" sorry";
val side_b =
  ATest.theory_of_text "Argument_Test_B" [base16]
    ("lemma (in pm) t16b [concept_export, arg_term \"one\"]: \"tag16b (pm.one \<S>)\" sorry\n" ^
     "concept_instance zp16: pre where carrier = \"UNIV :: int set\" (transparent)  " ^
     "rel = \"(+)\" (transparent)  u = \"0\" (transparent) sorry");
val merged = Theory.begin_theory ("Argument_Test_C", Position.none) [side_a, side_b];
fun source16 thy c =
  let val ctxt = Proof_Context.init_global thy in
    (case ATest.made_notes ctxt "pre" c 1 of
      [note] => ATest.note_values "arg_term" note
    | _ => [])
  end;
val ctxt_c = Proof_Context.init_global merged;
val _ = ATest.out ("  sources: " ^
  commas (map (ATest.shown_term ctxt_c) (source16 side_a "tag16a" @ source16 side_b "tag16b")));
val _ = ATest.check "16. the source of each side is the same in the merge"
  (not (null (source16 side_a "tag16a")) andalso not (null (source16 side_b "tag16b")) andalso
    eq_list (op aconv) (source16 side_a "tag16a", source16 merged "tag16a") andalso
    eq_list (op aconv) (source16 side_b "tag16b", source16 merged "tag16b"));
val _ = ATest.check "16. zp16 of the second side takes the note of the first at the merge"
  (ATest.args ctxt_c "arg_term" (ATest.the_held ctxt_c "zp16" "tag16a" 0) = ["(+)"]);
\<close>


section \<open>17: a variable of an argument with the name of the parameter of a site\<close>

text \<open>\<open>?H\<close> occurs in the argument alone, and the parameter of \<open>sub\<close> is named \<open>H\<close>.  The first note calls that
  parameter by another name than the second, which has no argument, and the deletion still
  reaches the copy at \<open>zq\<close> that came through \<open>sub\<close>\<close>

consts tag17 :: "'a \<Rightarrow> bool"

lemma (in pm) t17 [simp, concept_export, arg_term "?H :: 'c set"]: "tag17 (pm.mult \<S>)" sorry

ML \<open>
fun simps17 ctxt =
  #simps (Raw_Simplifier.dest_ss (simpset_of ctxt)) |> map #2 |> filter (ATest.has_const "tag17");
val _ = app (fn th => ATest.out ("  " ^ ATest.shown \<^context> th)) (simps17 \<^context>);
val _ = ATest.check "17. t17 at zq, also through sub"
  (length (filter (fn th => ATest.has_const "zq" th andalso ATest.has_const "sub" th)
    (simps17 \<^context>)) = 1);
\<close>

declare (in pm) t17 [simp del]

ML \<open>
val _ = app (fn th => ATest.out ("  " ^ ATest.shown \<^context> th)) (simps17 \<^context>);
val _ = ATest.check "17. deleted at every site" (null (simps17 \<^context>));
\<close>


ML \<open>ATest.finish ()\<close>

end
