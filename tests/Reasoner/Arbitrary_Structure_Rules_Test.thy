(*Introduction rules about an arbitrary structure (CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md):
  what concept_intro and concept_extraction put into the record (entries of the intro table under
  a key of their own), delete and say (3.1, 3.3, 7.2, 7.3, 7.5, 8.5), and what concept_fact
  proves with them: the checks a, d, g, h and 0 of the measurement
  port/b2cond/bench/ways/Ways_Check.thy, with the values the plan gives.  Each check
  is an assertion; what is checked goes to arbitrary_structure_rules_test.out next to this
  theory.  The declarations in the theory alone, and those in proofs and local contexts, are in
  Local_Context_Warn_Test*)
theory Arbitrary_Structure_Rules_Test
  imports Concept.Concept
begin

ML_file "../thread_messages.ML"

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a comm_monoid = "'a monoid"
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
concept 'a comm_group = "'a group" + assumes cm: "comm_monoid (group.monoid \<S>)"
concept 'a ring = "'a monoid" + add: "'a comm_group" where carrier = carrier
concept 'a cring = "'a ring" + assumes cm: "comm_monoid (ring.monoid \<S>)"
concept 'a domain = "'a cring" + assumes nontrivial: "carrier \<noteq> {}"
concept 'a field = "'a domain" + assumes one_in: "one \<in> carrier"
concept 'a graded = comp :: "nat \<Rightarrow> 'a group" + assumes gc: "comm_group (comp i)"

text \<open>An item of the list of ufield that only its item rule gives (plan 6.7)\<close>
axiomatization units :: "'a monoid \<Rightarrow> 'a group"
concept 'a ufield = "'a field" + assumes uc: "comm_group (units (ring.monoid \<S>))"

axiomatization q :: "'a ring \<Rightarrow> bool" and qm :: "'a monoid \<Rightarrow> bool"
  and qg :: "'a graded \<Rightarrow> nat \<Rightarrow> bool" and gf :: "'a graded \<Rightarrow> nat \<Rightarrow> nat"
  and giso :: "'a group \<Rightarrow> 'a group \<Rightarrow> bool"
  where fdc: "domain R \<Longrightarrow> finite (monoid.carrier (ring.monoid R)) \<Longrightarrow> field R"
    and fdc_swapped: "finite (monoid.carrier (ring.monoid R)) \<Longrightarrow> domain R \<Longrightarrow> field R"
    and fd: "domain R \<Longrightarrow> field R"
    and fd_int: "domain (Z :: int ring) \<Longrightarrow> field Z"
    and cfI: "cring R \<Longrightarrow>
      (\<And>x. x \<in> monoid.carrier (ring.monoid R) \<Longrightarrow>
        \<exists>y \<in> monoid.carrier (ring.monoid R). monoid.mult (ring.monoid R) x y = monoid.one (ring.monoid R)) \<Longrightarrow>
      field R"
    and L1: "ring R \<Longrightarrow>
      (\<And>x y. x \<in> monoid.carrier (ring.monoid R) \<Longrightarrow> y \<in> monoid.carrier (ring.monoid R) \<Longrightarrow>
        monoid.mult (ring.monoid R) x y = monoid.mult (ring.monoid R) y x) \<Longrightarrow> cring R"
    and cgI: "group G \<Longrightarrow> comm_monoid (group.monoid G) \<Longrightarrow> comm_group G"
    and crI: "ring R \<Longrightarrow> comm_monoid (ring.monoid R) \<Longrightarrow> cring R"
    and fdu: "domain R \<Longrightarrow> finite (monoid.carrier (ring.monoid R)) \<Longrightarrow> ufield R"
    and cmc: "concept M \<Longrightarrow> qm M \<Longrightarrow> comm_monoid M"
    and ringI: "comm_group (ring.add R) \<Longrightarrow> monoid (ring.monoid R) \<Longrightarrow> q R \<Longrightarrow> ring R"
    and ringI_c: "concept R \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> q R \<Longrightarrow> ring R"
    and ringI_q:
      "q R \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> monoid (ring.monoid R) \<Longrightarrow> ring R"
    and ring_cv: "concept (ring.add R) \<Longrightarrow> q R \<Longrightarrow> ring R"
    and gI: "(\<And>i. i < n \<Longrightarrow> comm_group (graded.comp Gr i)) \<Longrightarrow> qg Gr n \<Longrightarrow> graded Gr"
    and gI_bad: "(\<And>i. comm_group (graded.comp Gr (gf Gr i))) \<Longrightarrow> graded Gr"
    and iso: "group G \<Longrightarrow> giso G H \<Longrightarrow> group H"
    and no_concept: "qm M \<Longrightarrow> comm_monoid M"

text \<open>A rule about one structure, for the table at its key; and two statements of one rule
  about an arbitrary structure, concept on R and on its major view: one form\<close>
axiomatization zr :: "int ring" where fz: "q zr \<Longrightarrow> field zr"
  and fdc_r: "concept R \<Longrightarrow> domain R \<Longrightarrow>
    finite (monoid.carrier (ring.monoid R)) \<Longrightarrow> field R"
  and fdc_v: "concept (ring.monoid R) \<Longrightarrow> domain R \<Longrightarrow>
    finite (monoid.carrier (ring.monoid R)) \<Longrightarrow> field R"

ML \<open>
structure AR =
struct

structure R = Concept_Reasoner;
val clean = Protocol_Message.clean_output;
(*with Isabelle's own uncheck phase alone, so that the test sees the term, not a notation of it*)
fun show ctxt t = clean (Pretty.string_of
  (Syntax.unparse_term ctxt (singleton (Proof_Context.standard_term_uncheck ctxt) t)));
val out = \<^master_dir> + \<^path>\<open>arbitrary_structure_rules_test.out\<close>;
val _ = File.write out "";
fun note s = File.append out (s ^ "\n");
fun check name actual expected =
  (note ((if actual = expected then "PASS " else "FAIL ") ^ name ^ ": " ^ actual);
   if actual = expected then ()
   else error ("arbitrary structure rules test, " ^ name ^ ": " ^ quote actual ^ ", expected " ^
     quote expected));

(*the theory before any rule of this theory is declared, and its theorems: those that a later
  ML block names belong to a later theory*)
val base = \<^theory>;
fun thm name = Global_Theory.get_thm base name;

(*a theory with parents, made here and ended*)
fun child name parents f =
  Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));

(*the theory that the attribute text, as "concept_intro !" or "concept_extraction del", gives on
  th*)
fun declared text th thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val toks =
      Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
    val src =
      Attrib.check_src ctxt (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
  in #2 (Thm.theory_attributes [Attrib.attribute_global thy src] th thy) end;

(*f on x: its result or its error, and the warnings and tracing lines that it gives in this
  thread*)
fun said f x =
  let
    val ((y, traces), warnings) =
      Thread_Messages.warnings (fn () =>
        Thread_Messages.tracing (fn () =>
          Exn.Res (f x) handle ERROR msg => Exn.Exn (ERROR (clean msg))));
  in (y, warnings, traces) end;

fun record thy = R.arbitrary_structure_rules (Proof_Context.init_global thy);
fun entry_of thy th =
  find_first (fn {rule, ...} => R.rule_prop rule aconv R.rule_prop th) (record thy);
fun in_record thy th = is_some (entry_of thy th);

fun safety_of thy th =
  (case Option.map #safety (entry_of thy th) of
    SOME R.Unsafe => "unsafe"
  | SOME R.Safe_By_User => "safe by user"
  | SOME R.Safe_By_System => "safe by the system"
  | NONE => "not in the record");

(*whether th, C ?S ==> D ?S, is registered as an entailment: the search reads one from C to D,
  which the definitions do not give (30 of CONCEPT_DESIGN_B_REASONING.md)*)
fun registered thy th =
  (case (Thm.prems_of th, Concept_Package.dest_fact thy (Thm.concl_of th)) of
    ([prem], SOME (D, _, _)) =>
      (case Concept_Package.dest_fact thy prem of
        SOME (C, _, _) =>
          is_some (Concept_Package.entailment_in_search thy C D) andalso
            is_none (Concept_Package.entailment thy C D)
      | NONE => false)
  | _ => false);

(*what a declaration does with th: "record"; "entailment", registered as one; "table", an entry
  of the intro table at another key than that of the record; "forward-use rule", recorded as
  one (28 of CONCEPT_DESIGN_B_REASONING.md); "neither"; or its error*)
fun outcome text th =
  (case said (declared text th) base of
    (Exn.Res thy, _, _) =>
      if in_record thy th then "record"
      else if registered thy th then "entailment"
      else if member (op aconv) (R.theory_propositions thy) (R.rule_prop th) then "table"
      else if member (op aconv) (R.forward_use_rules thy) (R.rule_prop th)
      then "forward-use rule"
      else "neither"
  | (Exn.Exn (ERROR msg), _, _) => msg
  | (Exn.Exn exn, _, _) => Exn.reraise exn);

fun warnings_of text th thy = #2 (said (declared text th) thy);

fun fix vars ctxt =
  let val Ts = map (Syntax.read_typ ctxt o snd) vars in
    #2 (Proof_Context.add_fixes
      (map2 (fn (x, _) => fn T => (Binding.name x, SOME T, NoSyn)) vars Ts) ctxt)
  end;

(*a context of thy with R and G fixed and the facts in hand, as the assumptions of a statement
  put them*)
fun handed thy facts =
  let
    val ctxt = fix [("R", "'a ring"), ("G", "'a group")] (Proof_Context.init_global thy);
    val (ths, ctxt') =
      fold_map (fn s => fn c =>
        let val ([th], c') = Assumption.add_assumes [Thm.cterm_of c (Syntax.read_prop c s)] c
        in (th, c') end) facts ctxt;
  in R.extract_concepts ths ctxt' end;

(*what the method concept_fact does with the goal: proved, with what it leaves, or not*)
fun proves ctxt goal =
  (case
    Seq.pull (Concept_Fact.concept_fact_tac
      {instantiate = true, conditions = true, max_distance = NONE, warn_goal_limit = false} ctxt 1
      (Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt goal))))
   of
    SOME (st, _) =>
      (case Thm.prems_of st of
        [] => "proved"
      | left => "proved, left: " ^ commas (map (show ctxt) left))
  | NONE => "not proved");

fun has sub s = String.isSubstring sub s;
val fin = "finite (monoid.carrier (ring.monoid R))";

end
\<close>


section \<open>0: no lemma is declared\<close>

text \<open>Catches: a goal proved without the rule that the plan needs for it.\<close>

ML \<open>
  val _ = AR.note "== 0: no lemma declared";
  val _ =
    AR.check "0: domain R and the condition in hand: field R"
      (AR.proves (AR.handed AR.base ["domain R", AR.fin]) "field R") "not proved";
  val _ = AR.check "0: the record is empty" (string_of_int (length (AR.record AR.base))) "0";
\<close>


section \<open>Which rules go into the record (3.1, 3.3; 7.3 to 7.5)\<close>

text \<open>Catches: a shape that the plan takes refused, or one that it refuses taken (a premise
  of the predicate concept on a view, a premise on another variable or on an index with the
  structure in it); C ?S ==> D ?S at every type not registered as an entailment, or at one type
  registered as one (30 of CONCEPT_DESIGN_B_REASONING.md); a part that is a component under an
  index not counted; concept_extraction not doing what concept_intro does, also where it took the
  rule as an extraction rule before (6.8); the rule put at another key of the intro table (that
  of its structure).  A refused rule that concept_extraction accepts without a word is pointed
  there; with a concept fact as its first premise it is a forward-use rule (28 of
  CONCEPT_DESIGN_B_REASONING.md).\<close>

ML \<open>
  val _ = AR.note "== which rules go into the record";
  val arbitrary = "A concept_intro rule cannot have a conclusion about an arbitrary ";
  (*C as it is printed: qualified where HOL has a constant of that name*)
  fun refused C v =
    let val C' = Proof_Context.extern_const \<^context> (Sign.intern_const \<^theory> C) in
      arbitrary ^ quote C' ^ " structure. The " ^ v ^ " in your " ^ quote (C' ^ " " ^ v) ^
        " must not be a variable"
    end;
  (*in the theory, where concept_extraction accepts the rule without a word (28 of
    CONCEPT_DESIGN_B_REASONING.md)*)
  fun to_extraction C =
    let val C' = Proof_Context.extern_const \<^context> (Sign.intern_const \<^theory> C) in
      arbitrary ^ quote C' ^ " structure. Please declare your rule [concept_extraction] instead"
    end;
  val cases =
    [("fdc", AR.thm "fdc", "record", "record"),
     ("fdc_swapped: the concept premise second", AR.thm "fdc_swapped", "record", "record"),
     ("fd_int: C ?S ==> D ?S at one type", AR.thm "fd_int", "record", "record"),
     ("cfI", AR.thm "cfI", "record", "record"),
     ("cgI: the further premise a concept fact", AR.thm "cgI", "record", "record"),
     ("cmc: concept ?M the only concept premise", AR.thm "cmc", "record", "record"),
     ("ringI: the concept premises on views", AR.thm "ringI", "record", "record"),
     ("ringI_c: concept ?R and a premise on a view", AR.thm "ringI_c", "record", "record"),
     ("ringI_q: the first premise a condition, an extraction rule before (6.8)", AR.thm "ringI_q",
      "record", "record"),
     ("gI: a premise on a component under an index, under !! and ==>", AR.thm "gI", "record",
      "record"),
     ("fd: C ?S ==> D ?S at every type, an entailment", AR.thm "fd", "entailment",
      "entailment"),
     ("ring_cv: on a view, of the predicate concept only", AR.thm "ring_cv",
      to_extraction "ring", "forward-use rule"),
     ("iso: on another variable", AR.thm "iso", refused "group" "?H",
      "A concept_extraction rule cannot have a conclusion about a structure unconstrained in \
      \the first premise: ?H. Please move a premise that contains ?H to the front"),
     ("no_concept: no concept premise", AR.thm "no_concept", to_extraction "comm_monoid",
      "neither")];
  val _ = cases |> List.app (fn (name, th, intro, extraction) =>
    (AR.check ("concept_intro, " ^ name) (AR.outcome "concept_intro" th) intro;
     AR.check ("concept_extraction, " ^ name) (AR.outcome "concept_extraction" th) extraction));
  (*an index that has the structure in it: no component of it*)
  val _ =
    AR.check "concept_intro, gI_bad: an index with ?Gr in it"
      (AR.outcome "concept_intro" (AR.thm "gI_bad")) (refused "graded" "?Gr");
  (*the record is a part of the intro table: entries of the theory, under a key that no goal
    has*)
  val fdc = AR.thm "fdc";
  val t = AR.declared "concept_intro" fdc AR.base;
  val _ =
    AR.check "fdc: among the entries of the theory"
      (Bool.toString
        (member (op aconv) (Concept_Reasoner.theory_propositions t)
          (Concept_Reasoner.rule_prop fdc)))
      "true";
  val _ =
    AR.check "fdc: not among the entries at the key of the goal field ?R"
      (Bool.toString
        (exists (fn {rule, ...} => Concept_Reasoner.rule_prop rule aconv
            Concept_Reasoner.rule_prop fdc)
          (Concept_Reasoner.entries_for (Proof_Context.init_global t)
            (Syntax.read_prop
              (Proof_Context.set_mode Proof_Context.mode_schematic (Proof_Context.init_global t))
              "field (?R :: 'a ring)"))))
      "false";
  val _ =
    AR.check "fdc: an entry of the user, of field"
      (case AR.entry_of t fdc of
        SOME {concept, user, ...} => concept ^ ", " ^ Bool.toString user
      | NONE => "none")
      (#1 (the (Concept_Package.dest_fact \<^theory> (Thm.concl_of fdc))) ^ ", true");
\<close>


section \<open>The warning where concept ?S is the only concept premise (7.2, 7.3, 7.30)\<close>

text \<open>Catches: the warning missing, in the words of the other attribute, or kept for concept
  ?R with a premise on a view (the variant withdrawn by 7.30); concept_extraction warning or
  refusing in either mode.\<close>

ML \<open>
  val _ = AR.note "== the warning";
  fun warned text th = space_implode " | " (AR.warnings_of text th AR.base);
  val fdc = AR.thm "fdc";
  val _ =
    AR.check "concept_intro, cmc" (warned "concept_intro" (AR.thm "cmc"))
      "A concept_intro rule whose only concept premise is \"concept ?M\" performs poorly";
  val _ =
    AR.check "concept_extraction, cmc" (warned "concept_extraction" (AR.thm "cmc"))
      "A concept_extraction rule whose only concept premise is \"concept ?M\" performs poorly";
  val _ = AR.check "concept_intro, ringI_c" (warned "concept_intro" (AR.thm "ringI_c")) "";
  val _ = AR.check "concept_intro, ringI" (warned "concept_intro" (AR.thm "ringI")) "";
  val _ =
    AR.check "concept_extraction, fdc, flex mode" (warned "concept_extraction" fdc) "";
  val strict = Config.put_global Concept_Package.strict_mode true AR.base;
  val _ =
    AR.check "concept_extraction, fdc, strict mode"
      (space_implode " | " (AR.warnings_of "concept_extraction" fdc strict)) "";
  val _ =
    AR.check "concept_extraction, fdc, strict mode: in the record"
      (Bool.toString (AR.in_record (AR.declared "concept_extraction" fdc strict) fdc))
      "true";
\<close>


section \<open>check_extraction (7.3)\<close>

text \<open>Catches: the answer to a tool still the refusal of a concept fact as the first
  premise, also for an entailment (30 of CONCEPT_DESIGN_B_REASONING.md).\<close>

ML \<open>
  val _ = AR.note "== check_extraction";
  fun verdict ctxt th =
    (case Concept_Reasoner.check_extraction ctxt th of
      Concept_Reasoner.Accepted => "accepted"
    | Concept_Reasoner.Refused msg => "refused: " ^ AR.clean msg
    | Concept_Reasoner.Not_Accepted {text, ...} => "not accepted: " ^ text);
  val flex = Proof_Context.init_global AR.base;
  val strict = Config.put Concept_Package.strict_mode true flex;
  val _ =
    [("fdc", AR.thm "fdc"), ("ringI", AR.thm "ringI"), ("gI", AR.thm "gI"),
     ("cmc", AR.thm "cmc")]
    |> List.app (fn (name, th) =>
      (AR.check ("flex mode, " ^ name) (verdict flex th) "accepted";
       AR.check ("strict mode, " ^ name) (verdict strict th) "accepted"));
  val _ =
    AR.check "fd, an entailment" (verdict flex (AR.thm "fd")) "accepted";
\<close>


section \<open>Two declarations of one rule; a merge (3.1)\<close>

text \<open>Catches: the later declaration or the first parent winning, not the stronger mark; a
  rule kept twice.\<close>

ML \<open>
  val _ = AR.note "== two declarations of one rule, and a merge";
  val fdc = AR.thm "fdc";
  val unsafe_then_safe =
    AR.base |> AR.declared "concept_intro" fdc |> AR.declared "concept_intro !" fdc;
  val safe_then_unsafe =
    AR.base |> AR.declared "concept_intro !" fdc |> AR.declared "concept_intro" fdc;
  val _ = AR.check "unsafe, then safe" (AR.safety_of unsafe_then_safe fdc) "safe by user";
  val _ = AR.check "safe, then unsafe" (AR.safety_of safe_then_unsafe fdc) "safe by user";
  val _ =
    AR.check "safe, then by concept_extraction"
      (AR.safety_of
        (AR.base |> AR.declared "concept_intro !" fdc |> AR.declared "concept_extraction" fdc)
        fdc)
      "safe by user";
  val _ =
    AR.check "one rule in the record" (string_of_int (length (AR.record unsafe_then_safe))) "1";
  val ta = AR.child "Arbitrary_A" [AR.base] (AR.declared "concept_intro" fdc);
  val tb = AR.child "Arbitrary_B" [AR.base] (AR.declared "concept_intro !" fdc);
  val _ =
    AR.check "merge of an unsafe and a safe one"
      (AR.safety_of (AR.child "Arbitrary_AB" [ta, tb] I) fdc) "safe by user";
  val _ =
    AR.check "merge the other way"
      (AR.safety_of (AR.child "Arbitrary_BA" [tb, ta] I) fdc) "safe by user";
  val _ =
    AR.check "merge: one rule"
      (string_of_int (length (AR.record (AR.child "Arbitrary_AB2" [ta, tb] I)))) "1";
\<close>


section \<open>Deletion (3.1)\<close>

text \<open>Catches: one attribute not deleting what the other declared; a deletion that finds the
  rule warning that it is not declared; a deletion that a merge does not undo; concept_extraction
  del deleting a rule of concept_intro about a structure.\<close>

ML \<open>
  val _ = AR.note "== deletion";
  val fdc = AR.thm "fdc";
  fun deleted declare delete =
    let
      val thy = AR.declared declare fdc AR.base;
      val (res, warnings, _) = AR.said (AR.declared delete fdc) thy;
      val thy' = Exn.release res;
    in
      Bool.toString (AR.in_record thy' fdc) ^ ", " ^ string_of_int (length warnings) ^
        " warnings"
    end;
  val _ =
    AR.check "concept_intro, then concept_intro del"
      (deleted "concept_intro" "concept_intro del") "false, 0 warnings";
  val _ =
    AR.check "concept_intro, then concept_extraction del"
      (deleted "concept_intro" "concept_extraction del") "false, 0 warnings";
  val _ =
    AR.check "concept_extraction, then concept_intro del"
      (deleted "concept_extraction" "concept_intro del") "false, 0 warnings";
  val _ =
    AR.check "concept_intro !, then concept_intro del"
      (deleted "concept_intro !" "concept_intro del") "false, 0 warnings";
  (*fz is a rule about the structure zr: an entry at its key, which concept_extraction never
    declares*)
  val fz = AR.thm "fz";
  val _ =
    AR.check "fz: concept_intro, then concept_extraction del"
      (AR.declared "concept_intro" fz AR.base
       |> #1 o AR.said (AR.declared "concept_extraction del" fz) |> Exn.release
       |> (fn thy => member (op aconv) (Concept_Reasoner.theory_propositions thy)
            (Concept_Reasoner.rule_prop fz))
       |> Bool.toString)
      "true";
  (*fdc_r and fdc_v have one form, so one entry, with both declarations as its sources: either
    deletion leaves the entry of the other*)
  val fdc_r = AR.thm "fdc_r" and fdc_v = AR.thm "fdc_v";
  fun entries thy = map (Thm.prop_of o #rule) (AR.record thy);
  val both = AR.base |> AR.declared "concept_intro" fdc_r |> AR.declared "concept_extraction" fdc_v;
  val _ =
    AR.check "fdc_r and fdc_v: one entry"
      (string_of_int (length (entries both)) ^ ", " ^
        Bool.toString (entries both = entries (AR.declared "concept_intro" fdc_r AR.base)))
      "1, true";
  fun left delete th =
    AR.said (AR.declared delete th) both |> #1 |> Exn.release |> entries |> length
    |> string_of_int;
  val _ =
    AR.check "fdc_r and fdc_v, concept_intro del of fdc_r" (left "concept_intro del" fdc_r) "1";
  val _ =
    AR.check "fdc_r and fdc_v, concept_extraction del of fdc_v"
      (left "concept_extraction del" fdc_v) "1";
  val _ =
    AR.check "fdc_r and fdc_v, both deleted"
      (both |> AR.declared "concept_intro del" fdc_r |> AR.declared "concept_extraction del" fdc_v
       |> entries |> length |> string_of_int)
      "0";
  val (_, warnings, _) = AR.said (AR.declared "concept_intro del" fdc) AR.base;
  val _ =
    AR.check "concept_intro del of a rule not declared"
      (Bool.toString
        (case warnings of
          [w] => String.isPrefix "Not a declared concept_intro rule:" w
        | _ => false))
      "true";
  (*as a rule leaves the simpset by "simp del": a merge with a theory that has it brings it back*)
  val td =
    AR.child "Arbitrary_Del" [AR.base]
      (AR.declared "concept_intro" fdc #> AR.declared "concept_intro del" fdc);
  val ta = AR.child "Arbitrary_D" [AR.base] (AR.declared "concept_intro" fdc);
  val _ =
    AR.check "a merge brings it back"
      (Bool.toString (AR.in_record (AR.child "Arbitrary_DA" [td, ta] I) fdc)) "true";
\<close>


section \<open>match_rule on the rules of the record\<close>

text \<open>What match_rule makes of a rule whose structure is a variable, for the search (concept
  A1): it applies to the goals of the concepts that its concept gives, and to no other.\<close>

ML \<open>
  val _ = AR.note "== match_rule";
  val fdc = AR.thm "fdc";
  val thy = AR.declared "concept_intro" fdc AR.base;
  val ctxt = AR.handed thy [];
  val entry = the (AR.entry_of thy fdc);
  fun probe goal =
    let
      val (res, _, traces) =
        AR.said (fn () =>
          Concept_Reasoner.match_rule ctxt {trace = true} (Syntax.read_prop ctxt goal) entry) ();
    in
      (case Exn.release res of
        SOME {premises, ...} =>
          "applies, premises: " ^ commas (map (AR.show ctxt) premises)
      | NONE => "does not apply" ^ (if null traces then "" else ": " ^ space_implode " | " traces))
    end;
  val premises = "domain R, " ^ AR.fin;
  val _ = AR.check "field R" (probe "field R") ("applies, premises: " ^ premises);
  val _ = AR.check "ring R" (probe "ring R") ("applies, premises: " ^ premises);
  val _ =
    AR.check "domain R: one of its premises is the goal"
      (Bool.toString (AR.has "one of its premises is the goal" (probe "domain R"))) "true";
  val _ =
    AR.check "group G: of a concept that field does not give" (probe "group G") "does not apply";
\<close>


section \<open>What concept_fact proves with the rules of the record: a, g, h\<close>

text \<open>Catches: the record not read at a goal without a step that closes it at once (a, h); the
  solutions of two rules not joined (a); the record not read at a premise that an item rule
  poses (g).\<close>

declare fdc [concept_intro] and cfI [concept_intro] and cgI [concept_intro] and crI [concept_intro]
  and fdu [concept_intro]

ML \<open>
  val _ = AR.note "== a: fdc is used at field R";
  val _ =
    AR.check "a: the declaration in the theory has its position"
      (Bool.toString
        (is_some (Position.line_of (#pos (the (AR.entry_of \<^theory> (AR.thm "fdc")))))))
      "true";
  val _ =
    AR.check "a: domain R and the condition in hand: field R"
      (AR.proves (AR.handed \<^theory> ["domain R", AR.fin]) "field R") "proved";
  (*the conditions of fdc and cfI, joined by "or" (plan 6.3)*)
  val r = AR.proves (AR.handed \<^theory> ["domain R"]) "field R";
  val _ = AR.note ("  a: domain R in hand: field R: " ^ r);
  val _ =
    AR.check "a: domain R in hand: field R, the conditions of fdc and cfI left, joined by or"
      (Bool.toString (AR.has "proved, left: " r andalso AR.has "\<or>" r andalso AR.has "finite" r))
      "true";

  (*plan 6.7: used forward, fdu would store the item; tried by the search, it is proved by its
    item rule, which poses ufield R*)
  val _ = AR.note "== g: an item of the list of ufield that only its item rule gives (plan 6.7)";
  val c = AR.handed \<^theory> ["domain R", AR.fin];
  val _ = AR.check "g: ufield R" (AR.proves c "ufield R") "proved";
  val _ =
    AR.check "g: the item comm_group (units (ring.monoid R))"
      (AR.proves c "comm_group (units (ring.monoid R))") "proved";

  val _ = AR.note "== h: rules whose further premise is a concept fact (cgI, crI)";
  val _ =
    AR.check "h: group G and comm_monoid (group.monoid G) in hand: comm_group G"
      (AR.proves (AR.handed \<^theory> ["group G", "comm_monoid (group.monoid G)"]) "comm_group G")
      "proved";
  val _ =
    AR.check "h: ring R and comm_monoid (ring.monoid R) in hand: cring R"
      (AR.proves (AR.handed \<^theory> ["ring R", "comm_monoid (ring.monoid R)"]) "cring R")
      "proved";
\<close>


section \<open>d: a chain of two rules declared in two theories\<close>

text \<open>Catches: a merge that keeps the record of one parent; the record not read at a goal that
  a rule of the record poses.\<close>

ML \<open>
  val _ = AR.note "== d: L1 (ring to cring) in one theory, cfI (cring to field) in another";
  val ta = AR.child "Arbitrary_Chain_A" [AR.base] (AR.declared "concept_intro" (AR.thm "L1"));
  val tb = AR.child "Arbitrary_Chain_B" [AR.base] (AR.declared "concept_intro" (AR.thm "cfI"));
  val chain = AR.child "Arbitrary_Chain" [ta, tb] I;
  val _ = AR.check "d: the merge has both" (string_of_int (length (AR.record chain))) "2";
  val r = AR.proves (AR.handed chain ["ring R"]) "field R";
  val _ = AR.note ("  d: ring R in hand: field R: " ^ r);
  val _ =
    AR.check "d: ring R in hand: field R, the conditions of L1 and cfI left"
      (Bool.toString
        (AR.has "proved, left: " r andalso AR.has "y x" r andalso AR.has "\<exists>y" r))
      "true";
  (*nothing gives ring R: the rules of the record are tried and their premises stay unproved*)
  val c = AR.handed chain ["monoid (ring.monoid R)"];
  val (res, _, lines) =
    AR.said (fn () => AR.proves (Config.put Concept_Type.trace true c) "field R") ();
  val _ = AR.check "d: nothing gives ring R: field R" (Exn.release res) "not proved";
  fun needs goal premise =
    exists (fn l =>
      String.isPrefix "concept_fact: a rule" l andalso
      String.isSuffix
        (" for " ^ quote goal ^ " needs " ^ quote premise ^
          ", which was not proved automatically") l)
      lines;
  val _ = AR.note ("  d: the lines of the trace: " ^ space_implode " | " lines);
  val _ =
    AR.check "d: cfI was tried at field R, and L1 at cring R"
      (Bool.toString (needs "field R" "cring R" andalso needs "cring R" "ring R")) "true";
\<close>


section \<open>The first premise of an extraction rule as a premise of the goal (6.8)\<close>

text \<open>Catches: the first premise of fdc_swapped or ringI_q, a condition at the goal now, not
  closed by a premise of the goal, which is what using hands over; that condition not left where
  nothing gives it; the goal proved without the rule.\<close>

ML \<open>
  val _ = AR.note "== the first premise of an extraction rule as a premise of the goal (6.8)";
  val swapped = AR.declared "concept_extraction" (AR.thm "fdc_swapped") AR.base;
  val ring_q = AR.declared "concept_extraction" (AR.thm "ringI_q") AR.base;
  val parts = ["comm_group (ring.add R)", "monoid (ring.monoid R)"];
  val fin_field = AR.fin ^ " \<Longrightarrow> field R";
  val results =
    [("fdc_swapped not declared, domain R in hand: " ^ AR.fin ^ " ==> field R",
      AR.proves (AR.handed AR.base ["domain R"]) fin_field, "not proved"),
     ("fdc_swapped, domain R in hand: " ^ AR.fin ^ " ==> field R",
      AR.proves (AR.handed swapped ["domain R"]) fin_field, "proved"),
     ("fdc_swapped, domain R in hand: field R",
      AR.proves (AR.handed swapped ["domain R"]) "field R", "proved, left: " ^ AR.fin),
     ("ringI_q not declared, the views in hand: q R ==> ring R",
      AR.proves (AR.handed AR.base parts) "q R \<Longrightarrow> ring R", "not proved"),
     ("ringI_q, the views in hand: q R ==> ring R",
      AR.proves (AR.handed ring_q parts) "q R \<Longrightarrow> ring R", "proved"),
     ("ringI_q, the views in hand: ring R",
      AR.proves (AR.handed ring_q parts) "ring R", "proved, left: q R")];
  (*all noted before the first check*)
  val _ = List.app (fn (name, r, _) => AR.note ("  " ^ name ^ ": " ^ r)) results;
  val _ = List.app (fn (name, r, expected) => AR.check name r expected) results;
\<close>


section \<open>A premise on a view that a projection equation changes\<close>

text \<open>In kk the view ring.monoid (kk.r X) is kk.m X, so that the first fact is not in the form that
  Lm writes: the search proves the premise of Lm all the same, and an item of ufield through it.
  The item of with_extra is about a structure of its own, which no item rule gives: it is there
  once with_extra (kk.r X) is a fact\<close>

concept 'a kk = m: "'a monoid" + r: "'a ring" where monoid = m

axiomatization Extra :: "int group"
concept 'a with_extra = "'a ring" + assumes extra: "group Extra"

axiomatization where
  Lm: "monoid (ring.monoid R) \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> q R \<Longrightarrow> ufield R"
  and Lm_extra:
    "monoid (ring.monoid R) \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> q R \<Longrightarrow> with_extra R"

declare Lm [concept_intro] and Lm_extra [concept_intro]

context
  notes [[auto_concept_extraction]]
begin

lemma
  fixes X :: "int kk"
  assumes m: "monoid (ring.monoid (kk.r X))" and "comm_group (ring.add (kk.r X))" and "q (kk.r X)"
  shows True
proof -
  ML_val \<open>
    val form = the (Concept_Reasoner.form_of_goal \<^context> (Thm.prop_of @{thm m}));
    val _ =
      AR.check "the projection equation changes the form of the first fact"
        (Value.print_bool (Concept_Reasoner.form_prop form aconv \<^prop>\<open>monoid (kk.m X)\<close>)) "true";
  \<close>
  have "comm_group (units (kk.m X))" by concept_fact
  have "ufield (kk.r X)" by concept_fact
  ML_val \<open>
    AR.check "group Extra, before with_extra (kk.r X) is a fact"
      (AR.proves \<^context> "group Extra") "not proved"
  \<close>
  have "with_extra (kk.r X)" by concept_fact
  have "group Extra" by concept_fact
  show True ..
qed

end

declare Lm [concept_intro del] and Lm_extra [concept_intro del]


section \<open>The host premise of an instance by a rule whose first premise is a relation (C 7.4)\<close>

text \<open>The conditions of the instance are premises in force where its host is proved, the relation
  q R among them: so ringI_q gives the host ring R without a condition, and the iff of the instance
  has no conjunct ring S\<close>

declare ringI_q [concept_extraction]

ML \<open>
  val host =
    Concept_Fact.host_premise \<^theory>
      {host = \<^prop>\<open>ring R\<close>,
       conditions =
        [\<^prop>\<open>q R\<close>, \<^prop>\<open>comm_group (ring.add R)\<close>, \<^prop>\<open>monoid (ring.monoid R)\<close>]};
  val _ =
    AR.check "the host premise ring R from q R and the views of R"
      (Bool.toString (is_some host)) "true";
\<close>

concept_instance (in ring) hq: ring = "\<S>"
  if r: "q \<S>" and a: "comm_group (ring.add \<S>)" and m: "monoid (ring.monoid \<S>)"
  .

lemma "ring (ring.hq S) \<longleftrightarrow> q S \<and> comm_group (ring.add S) \<and> monoid (ring.monoid S)"
  by (rule ring.hq)

declare ringI_q [concept_extraction del]


section \<open>An entailment gives a variable of the goal no value\<close>

ML \<open>
  val ctxt =
    AR.handed (AR.declared "concept_intro" (AR.thm "fd") AR.base) ["domain R"]
    |> Proof_Context.set_mode Proof_Context.mode_schematic;
  val _ = AR.check "domain R in hand: field R" (AR.proves ctxt "field R") "proved";
  val _ = AR.check "domain R in hand: field ?A" (AR.proves ctxt "field ?A") "not proved";
\<close>

end
