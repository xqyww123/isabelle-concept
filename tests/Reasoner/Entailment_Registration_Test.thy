(*The entailments that the user registers by an attribute (30 of CONCEPT_DESIGN_B_REASONING.md;
  part_d_plan.md 2.1, 2.4, 2.5): what concept_intro and concept_extraction make of C ?S ==> D ?S;
  the warning for one that the definitions give, and its deletion; the search through a
  registered entailment, xOF and of_concept through one, stage one of concept_instance; a cycle;
  a refinement of the source declared after the registration; activation through one, with
  entailments the only forward-acting rules of the theory, and a row of its conclusion's concept
  reached through it (31.4); both orders of an entailment and an instance (32.5); the deletion
  by each attribute; a merge with a parent that has deleted it (35); a registered path shorter
  than that of the definitions; a merge that makes the closure again from two different lists;
  the layer of a block completed through one (32.7), and the export of a block that is one
  (38.1).  The texts in a proof, in a locale, a class and a bundle are in
  Local_Context_Warn_Test, which counts the warnings of the session.  Each check is an
  assertion; what is checked goes to entailment_registration_test.out next to this theory*)
theory Entailment_Registration_Test
  imports Concept.Concept
begin

ML_file "../thread_messages.ML"

concept 'a monoid = carrier :: "'a set" + one :: 'a
concept 'a domain = "'a monoid" + assumes nontrivial: "carrier \<noteq> {}"
concept 'a fin_domain = "'a domain" + assumes fin: "finite carrier"
concept 'a division = "'a monoid" + assumes one_in: "one \<in> carrier"
concept 'a field = "'a division" + assumes field_nontrivial: "carrier \<noteq> {}"

text \<open>Items on a structure that is not the concept's own: an activation that reaches them
  stores them (31.2), and no rule proves them otherwise\<close>

axiomatization Extra :: "int monoid" and Extra2 :: "int monoid"

concept 'a cyc = "'a monoid" + assumes cyc_one: "one \<in> carrier"
concept 'a cmon = "'a monoid" + assumes cmon_fin: "finite carrier" and cmon_extra: "domain Extra"
concept 'a rich = "'a field" + assumes rich_extra: "division Extra2"

text \<open>A chain of refinements from k4 up to k1, and kb below k1: the definitions go from k4 to
  k1 in 3 steps, k4kb and the definition of kb in 2\<close>

concept 'a k1 = "'a monoid" + assumes k1_one: "one \<in> carrier"
concept 'a k2 = "'a k1" + assumes k2_nontrivial: "carrier \<noteq> {}"
concept 'a k3 = "'a k2" + assumes k3_fin: "finite carrier"
concept 'a k4 = "'a k3" + assumes k4_triv: "True"
concept 'a kb = "'a k1" + assumes kb_triv: "True"

axiomatization pq :: "'a monoid \<Rightarrow> bool" and q :: "'a monoid \<Rightarrow> bool"
  and P :: "nat \<Rightarrow> bool" and mk :: "nat \<Rightarrow> int monoid"
  and zfd :: "int monoid" and Z7 :: "int monoid"
  where fd: "fin_domain S \<Longrightarrow> field S"
    and cc: "cyc S \<Longrightarrow> cmon S"
    and mc: "cmon S \<Longrightarrow> cyc S"
    and L2: "cmon S \<Longrightarrow> q S \<Longrightarrow> rich S"
    and cf: "concept S \<Longrightarrow> field S"
    and fin_dom: "fin_domain S \<Longrightarrow> domain S"
    and cyc_concept: "cyc S \<Longrightarrow> concept S"
    and cyc_cyc: "cyc S \<Longrightarrow> cyc S"
    and fd_zfd: "fin_domain zfd"
    and cyc_Z7: "cyc Z7"
    and mkfd: "P x \<Longrightarrow> fin_domain (mk x)"
    and k4kb: "k4 S \<Longrightarrow> kb S"

axiomatization where fd_int: "fin_domain (S :: int monoid) \<Longrightarrow> field S"

declare fd_zfd [concept_intro] and mkfd [concept_intro]

ML \<open>
structure ER =
struct

structure R = Concept_Reasoner;
structure P = Concept_Package;
val clean = Protocol_Message.clean_output;

val out =
  Path.append (Resources.master_directory \<^theory>)
    (Path.basic "entailment_registration_test.out");
val _ = File.write out "";
fun note s = File.append out (s ^ "\n");
fun check name b = (note ((if b then "PASS " else "FAIL ") ^ name); \<^assert> b);
fun check_is name actual expected =
  (note ((if actual = expected then "PASS " else "FAIL ") ^ name ^ ": " ^ actual);
   if actual = expected then ()
   else error ("entailment registration test, " ^ name ^ ": " ^ quote actual ^ ", expected " ^
     quote expected));

(*the theory before any rule about an arbitrary structure or entailment is declared, and its
  theorems: those that a later ML block names belong to a later theory*)
val base = \<^theory>;
fun thm name = Global_Theory.get_thm base name;

val fin_domain = \<^const_name>\<open>fin_domain\<close>;
val division = \<^const_name>\<open>division\<close>;
val field = \<^const_name>\<open>field\<close>;
val cyc = \<^const_name>\<open>cyc\<close>;
val cmon = \<^const_name>\<open>cmon\<close>;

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

(*f on x: its result or its error, and the warnings that it gives in this thread*)
fun said f x =
  Thread_Messages.warnings (fn () =>
    Exn.Res (f x) handle ERROR msg => Exn.Exn (ERROR (clean msg)));

(*the commands of a text run on thy in this thread: result of the state they end in, or the
  messages of the command that fails; and the warnings.  run: the theory they end with;
  in_block: the context they end in, inside a block that the text leaves open*)
fun commands result thy text =
  let
    fun go [] st = Exn.Res (result st)
      | go (tr :: trs) st =
          (case Toplevel.command_errors tr st of
            ([], SOME st') => go trs st'
          | (errs, _) => Exn.Exn (ERROR (cat_lines (map (clean o #2 o #1) errs))));
  in
    Thread_Messages.warnings (fn () =>
      go (Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text)
        (Toplevel.make_state (SOME (Context.Theory thy))))
  end;
fun run thy = commands Toplevel.theory_of thy;
fun in_block thy = commands Toplevel.context_of thy;

fun error_of (Exn.Exn (ERROR msg)) = msg
  | error_of (Exn.Exn exn) = Exn.reraise exn
  | error_of (Exn.Res _) = "no error";

(*the distance of the entailment from C to D that the search reads; none where it reads none*)
fun distance thy C D = Option.map #distance (P.entailment_in_search thy C D);

(*an entailment from C to D that the search reads and the definitions do not give*)
fun registered thy C D =
  is_some (P.entailment_in_search thy C D) andalso is_none (P.entailment thy C D);

(*the rows under the name that only activation reads, each by the proposition of its rule*)
fun rows_of thy name = map #source (R.activation_rules (Proof_Context.init_global thy) name);

(*the rules about an arbitrary structure that the search reads, by their propositions*)
fun searched thy =
  map (R.rule_prop o #rule) (R.arbitrary_structure_rules (Proof_Context.init_global thy));

fun has_prop props th = member (op aconv) props (R.rule_prop th);

(*a context of thy with R fixed and the facts in hand, as the assumptions of a statement put
  them*)
fun handed thy facts =
  let
    val ctxt0 = Proof_Context.init_global thy;
    val T = Syntax.read_typ ctxt0 "'a monoid";
    val ctxt = #2 (Proof_Context.add_fixes [(Binding.name "R", SOME T, NoSyn)] ctxt0);
    val (ths, ctxt') =
      fold_map (fn prop => fn c =>
        let val ([th], c') = Assumption.add_assumes [Thm.cterm_of c (Syntax.read_prop c prop)] c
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
      | left => "proved, left: " ^ commas (map (clean o Syntax.string_of_term ctxt) left))
  | NONE => "not proved");

(*whether a rule can be used on the goal, as stage one of concept_instance asks (7.4, 30)*)
fun applicable ctxt goal =
  Concept_Search.has_applicable_rule ctxt [] (Syntax.read_prop ctxt goal);

(*what the search reads of entailments from each concept N of Cs: rows_in_search, sorted, and
  the distance to each concept of Cs and of those rows*)
fun search_view thy Cs =
  Cs |> map (fn N =>
    let val rows = sort_strings (P.rows_in_search thy N)
    in (N, rows, map (fn C => (C, distance thy N C)) (distinct (op =) (Cs @ rows))) end);

(*the concepts of the premise and the conclusion of a theorem C ?S ==> D ?S, one structure
  variable in both*)
fun shape thy th =
  (case (Thm.prems_of th, P.dest_fact thy (Thm.concl_of th)) of
    ([prem], SOME (D, _, s)) =>
      (case P.dest_fact thy prem of
        SOME (C, _, s') => if is_Var s andalso s aconv s' then SOME (C, D) else NONE
      | NONE => NONE)
  | _ => NONE);

(*match_rule on the goal C R, read in ctxt, with the entry of the fact N R of ctxt: the concept
  distance, and whether the rule it makes concludes the goal*)
fun matched ctxt N C =
  let
    val goal = Syntax.read_prop ctxt (C ^ " R");
    val fact = Syntax.read_prop ctxt (N ^ " R");
    val entry =
      the (find_first (fn {rule, ...} => Thm.prop_of rule aconv fact) (R.entries_for ctxt goal));
    val m = the (R.match_rule ctxt {trace = false} goal entry);
  in (Lazy.force (#concept_distance m), Thm.concl_of (Lazy.force (#rule m)) aconv goal) end;

(*the theorem of this name: without premises, an instance of the conclusion of the rule, on t*)
fun filled thy name rule t =
  let val th = Global_Theory.get_thm thy name in
    note ("  " ^ name ^ ": " ^ clean (Thm.string_of_thm_global thy th));
    Thm.nprems_of th = 0 andalso
      Pattern.matches thy (Thm.concl_of rule, Thm.concl_of th) andalso
      Term.exists_subterm (fn u => u aconv t) (Thm.prop_of th)
  end;

end
\<close>


section \<open>What the attributes make of C ?S ==> D ?S (30, 29)\<close>

text \<open>Catches: an entailment refused, or put among the rules that the search reads, or
  without its row under C (31.3, 31.6), by any of the three ways of writing the attributes; a
  C ?S ==> D ?S at one type, or with the premise concept ?S, registered as an entailment.\<close>

ML \<open>
  val _ = ER.note "== what the attributes make of C ?S ==> D ?S";
  val fd = ER.thm "fd";
  val _ = ["concept_intro", "concept_intro !", "concept_extraction"] |> List.app (fn text =>
    let
      val (res, warnings) = ER.said (ER.declared text fd) ER.base;
      val thy = Exn.release res;
    in
      ER.check (text ^ ", fd: an entailment, fin_domain to field at 1, no warning")
        (ER.registered thy ER.fin_domain ER.field andalso
          ER.distance thy ER.fin_domain ER.field = SOME 1 andalso null warnings);
      ER.check (text ^ ", fd: not among the rules that the search reads")
        (not (ER.has_prop (ER.searched thy) fd));
      ER.check (text ^ ", fd: one row under fin_domain, none under field")
        (eq_list (op aconv) (ER.rows_of thy ER.fin_domain, [Concept_Reasoner.rule_prop fd]) andalso
          null (ER.rows_of thy ER.field));
      ER.check (text ^ ", fd: the record of forward-acting rules agrees with the declarations")
        (Concept_Reasoner.index_agrees thy)
    end);
  val fd_int = ER.thm "fd_int" and cf = ER.thm "cf";
  val _ = ["concept_intro", "concept_extraction"] |> List.app (fn text =>
    let
      val thy = ER.declared text fd_int ER.base;
      val (res, warnings) = ER.said (ER.declared text cf) ER.base;
      val thy' = Exn.release res;
    in
      ER.check
        (text ^ ", fd_int, C ?S ==> D ?S at one type: a rule that the search reads, no entailment")
        (ER.has_prop (ER.searched thy) fd_int andalso
          is_none (ER.distance thy ER.fin_domain ER.field));
      ER.check (text ^ ", cf, concept ?S ==> field ?S: a rule that the search reads, no entailment")
        (ER.has_prop (ER.searched thy') cf andalso
          not (ER.registered thy' (Concept_Type.base_name thy') ER.field));
      ER.check_is (text ^ ", cf: the warning of a rule whose only concept premise is concept ?S")
        (space_implode " | " warnings)
        ("A " ^ (if text = "concept_extraction" then "concept_extraction" else "concept_intro") ^
          " rule whose only concept premise is \"concept ?S\" performs poorly")
    end);
\<close>


section \<open>An entailment that the definitions give (30)\<close>

text \<open>Catches: the warning missing, in the words of the other attribute, an error in strict
  mode, the warning where the theory is not visible; anything stored, the list of
  Concept_Package and the record included: the attribute gives back the very theory it got,
  which it does for an application that changes nothing (the control); its deletion not saying
  that the rule is not declared.\<close>

ML \<open>
  val _ = ER.note "== an entailment that the definitions give";
  fun printed thy th = ER.clean (Syntax.string_of_term_global thy (Thm.prop_of th));
  val strict = Config.put_global Concept_Package.strict_mode true ER.base;
  val cases =
    [("fin_dom, to an ancestor", ER.thm "fin_dom"),
     ("cyc_concept, to the predicate concept", ER.thm "cyc_concept"),
     ("cyc_cyc, C = D", ER.thm "cyc_cyc")];
  val _ =
    ER.check_is "fin_dom as printed in the warning" (printed ER.base (ER.thm "fin_dom"))
      "fin_domain ?S \<Longrightarrow> domain ?S";
  val hidden = Context_Position.set_visible_global false ER.base;
  (*the control of the check below: the deletion of a rule that is not declared changes nothing
    where the theory is not visible, and the attribute gives back the very theory it got*)
  val (res, _) = ER.said (ER.declared "concept_intro del" (ER.thm "fin_dom")) hidden;
  val _ =
    ER.check "control: an attribute that changes nothing gives back the very theory"
      (Context.eq_thy (Exn.release res, hidden));
  val _ = cases |> List.app (fn (name, th) =>
    [("concept_intro", "concept_intro"), ("concept_intro !", "concept_intro"),
     ("concept_extraction", "concept_extraction")]
    |> List.app (fn (text, kind) =>
      [("flex mode", ER.base), ("strict mode", strict)] |> List.app (fn (mode, thy0) =>
        let
          val label = text ^ ", " ^ name ^ ", " ^ mode;
          val (res, warnings) = ER.said (ER.declared text th) thy0;
          val thy = Exn.release res;
        in
          ER.check_is (label ^ ": the warning") (space_implode " | " warnings)
            ("The " ^ kind ^ " rule " ^ quote (printed thy0 th) ^
              " is redundant and thus ignored");
          ER.check (label ^ ": nothing stored, the very theory given back")
            (Context.eq_thy (thy, thy0))
        end)));
  val (res, warnings) = ER.said (ER.declared "concept_intro" (ER.thm "fin_dom")) hidden;
  val _ =
    ER.check "a theory that is not visible: no warning, the very theory given back"
      (null warnings andalso Context.eq_thy (Exn.release res, hidden));
  val _ = [("concept_intro", "concept_intro del"), ("concept_extraction", "concept_extraction del")]
    |> List.app (fn (text, deletion) =>
      let
        val thy = Exn.release (#1 (ER.said (ER.declared text (ER.thm "fin_dom")) ER.base));
        val (_, warnings) = ER.said (ER.declared deletion (ER.thm "fin_dom")) thy;
        val kind = hd (space_explode " " deletion);
      in
        ER.check (deletion ^ " of fin_dom: Not a declared " ^ kind ^ " rule")
          (case warnings of
            [w] => String.isPrefix ("Not a declared " ^ kind ^ " rule:") w
          | _ => false)
      end);
\<close>


section \<open>Before any registration\<close>

ML \<open>
  val _ = ER.note "== before any registration";
  val thy = ER.base;
  val ctxt = Proof_Context.init_global thy;
  val _ =
    ER.check_is "fin_domain R in hand: field R"
      (ER.proves (ER.handed thy ["fin_domain R"]) "field R") "not proved";
  val _ =
    ER.check_is "cyc R in hand: domain Extra" (ER.proves (ER.handed thy ["cyc R"]) "domain Extra")
      "not proved";
  val _ =
    ER.check_is "the theory: domain Extra" (ER.proves ctxt "domain Extra") "not proved";
  val _ =
    ER.check "xOF: fin_domain zfd does not fill division ?S"
      (String.isSubstring " cannot fill "
        (ER.error_of (#1 (ER.run thy "lemmas x = division.one_in[xOF fd_zfd]"))));
  val _ =
    ER.check "of_concept: fin_domain zfd does not fill division ?S"
      (String.isSubstring " cannot fill "
        (ER.error_of
          (#1 (ER.run thy "lemmas x = division.one_in[of_concept \"fin_domain zfd\"]"))));
  val _ =
    ER.check "stage one: no rule can be used on field (mk a)"
      (not (ER.applicable ctxt "field (mk a)"));
  val _ =
    ER.check "stage one: cyc Z7 in hand, no rule can be used on cmon Z7"
      (not (ER.applicable (ER.handed thy ["cyc Z7"]) "cmon Z7"));
\<close>


section \<open>Registration in the theory: search, xOF, of_concept, stage one, activation\<close>

text \<open>Catches: the search not reading a registered entailment, or at another distance (30);
  the fill of xOF and of_concept not following it; stage one not counting a rule that reaches
  the obligation through it (30); the forward half off where entailments are the only
  forward-acting rules of the theory, so that the extra items of cmon on R are not stored
  (2.5 of the plan; 31.2).\<close>

declare fd [concept_intro] and cc [concept_extraction]

lemmas one_zfd = division.one_in[xOF fd_zfd]
lemmas one_zfd' = division.one_in[of_concept "fin_domain zfd"]

ML \<open>
  val _ = ER.note "== registration in the theory";
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val _ = ER.check "no rule that the search reads about an arbitrary structure"
    (null (ER.searched thy));
  val _ = ER.check "fin_domain to field 1, to division 2; cyc to cmon 1"
    (ER.distance thy ER.fin_domain ER.field = SOME 1 andalso
      ER.distance thy ER.fin_domain ER.division = SOME 2 andalso
      ER.distance thy ER.cyc ER.cmon = SOME 1);
  val c = ER.handed thy ["fin_domain R"];
  val _ = ER.check_is "fin_domain R in hand: field R" (ER.proves c "field R") "proved";
  val _ = ER.check_is "fin_domain R in hand: division R" (ER.proves c "division R") "proved";
  val _ =
    ER.check_is "cyc R in hand: cmon R" (ER.proves (ER.handed thy ["cyc R"]) "cmon R") "proved";
  val _ =
    ER.check "xOF: division.one_in filled by fin_domain zfd"
      (ER.filled thy "one_zfd" @{thm division.one_in} @{term zfd});
  val _ =
    ER.check "of_concept: division.one_in filled by fin_domain zfd"
      (ER.filled thy "one_zfd'" @{thm division.one_in} @{term zfd});
  val _ =
    ER.check "stage one: mkfd can be used on field (mk a)" (ER.applicable ctxt "field (mk a)");
  val _ =
    ER.check "stage one: cyc Z7 in hand, a rule can be used on cmon Z7"
      (ER.applicable (ER.handed thy ["cyc Z7"]) "cmon Z7");
  val _ =
    ER.check_is "activation: cyc R in hand, domain Extra"
      (ER.proves (ER.handed thy ["cyc R"]) "domain Extra") "proved";
  val _ = ER.check "the index agrees" (Concept_Reasoner.index_agrees thy);
\<close>


section \<open>A row of the conclusion's concept, reached through the entailment (31.4)\<close>

text \<open>Catches: the D t that the entailment walks not fetching the rows under D: L2, filed
  under cmon, at cmon R; the item of rich that it gives, rich R ==> division Extra2, not
  stored.\<close>

ML \<open>
  val _ = ER.note "== a row reached through the entailment";
  val _ =
    ER.check_is "before L2: cyc R and q R in hand, division Extra2"
      (ER.proves (ER.handed \<^theory> ["cyc R", "q R"]) "division Extra2") "not proved";
\<close>

declare L2 [concept_intro]

ML \<open>
  val _ =
    ER.check_is "L2: cyc R and q R in hand, division Extra2"
      (ER.proves (ER.handed \<^theory> ["cyc R", "q R"]) "division Extra2") "proved";
\<close>


section \<open>A cycle of two registered entailments\<close>

text \<open>Catches: the cycle not read both ways; a traversal through it that does not end.\<close>

declare mc [concept_intro]

ML \<open>
  val _ = ER.note "== a cycle";
  val thy = \<^theory>;
  val _ = ER.check "cyc to cmon 1, cmon to cyc 1"
    (ER.distance thy ER.cyc ER.cmon = SOME 1 andalso ER.distance thy ER.cmon ER.cyc = SOME 1);
  val _ =
    ER.check_is "cmon R in hand: cyc R" (ER.proves (ER.handed thy ["cmon R"]) "cyc R") "proved";
  val _ =
    ER.check_is "cyc R in hand: domain Extra, the traversal ends"
      (ER.proves (ER.handed thy ["cyc R"]) "domain Extra") "proved";
\<close>


section \<open>A refinement of the source declared after the registration\<close>

text \<open>Catches: a concept below cyc, declared later, that does not entail cmon, or whose facts
  do not fetch the row of cc under its ancestor cyc.\<close>

concept 'a scyc = "'a cyc" + assumes scyc_fin: "finite carrier"

ML \<open>
  val _ = ER.note "== a refinement declared after the registration";
  val thy = \<^theory>;
  val scyc = \<^const_name>\<open>scyc\<close>;
  val _ = ER.check "scyc to cmon 2" (ER.distance thy scyc ER.cmon = SOME 2);
  val c = ER.handed thy ["scyc R"];
  val _ = ER.check_is "scyc R in hand: cmon R" (ER.proves c "cmon R") "proved";
  val _ = ER.check_is "scyc R in hand: domain Extra" (ER.proves c "domain Extra") "proved";
\<close>


section \<open>Deletion by each attribute (31.6, 35)\<close>

text \<open>Catches: a deletion that leaves the entailment to the search, or its row, or what its
  row stored (domain Extra, at the fact cyc Z7 of the theory); a deletion that warns of a rule
  that is declared; concept_extraction del that misses an entailment.\<close>

ML \<open>
  val _ = ER.note "== deletion";
  val thy = ER.declared "concept_intro" @{thm cyc_Z7} \<^theory>;
  val _ =
    ER.check_is "cyc Z7 in the theory: domain Extra"
      (ER.proves (Proof_Context.init_global thy) "domain Extra") "proved";
  val _ = ["concept_intro del", "concept_extraction del"] |> List.app (fn deletion =>
    let
      val (res, warnings) = ER.said (ER.declared deletion @{thm cc}) thy;
      val thy' = Exn.release res;
    in
      ER.check (deletion ^ " of cc: no warning, no entailment from cyc to cmon, no row")
        (null warnings andalso is_none (ER.distance thy' ER.cyc ER.cmon) andalso
          null (ER.rows_of thy' ER.cyc) andalso Concept_Reasoner.index_agrees thy');
      ER.check_is (deletion ^ " of cc: cyc R in hand, cmon R")
        (ER.proves (ER.handed thy' ["cyc R"]) "cmon R") "not proved";
      ER.check_is (deletion ^ " of cc: the theory, domain Extra")
        (ER.proves (Proof_Context.init_global thy') "domain Extra") "not proved"
    end);
  val (res, warnings) = ER.said (ER.declared "concept_extraction del" @{thm fd}) \<^theory>;
  val thy' = Exn.release res;
  val _ =
    ER.check "concept_extraction del of fd, declared by concept_intro: gone, no warning"
      (null warnings andalso is_none (ER.distance thy' ER.fin_domain ER.field) andalso
        null (ER.rows_of thy' ER.fin_domain));
\<close>


section \<open>Both orders of an entailment and an instance (32.5)\<close>

text \<open>Catches: an instance of cyc declared before cc that the registration of cc does not
  walk (the late pass), so that the goals proved differ from those of the other order.\<close>

ML \<open>
  val _ = ER.note "== both orders of an entailment and an instance";
  val instance = "concept_instance z7: cyc where carrier = \"{0::nat..7}\"  one = \"3\" by auto";
  val orders =
    [("cc first", ER.run ER.base ("declare cc [concept_intro]\n" ^ instance)),
     ("the instance first", ER.run ER.base (instance ^ "\ndeclare cc [concept_intro]"))];
  val _ = orders |> List.app (fn (name, (res, _)) =>
    let
      val thy = Exn.release res;
      val ctxt = Proof_Context.init_global thy;
    in
      ER.note ("  " ^ name ^ ": " ^
        string_of_int (length (Concept_Reasoner.theory_propositions thy)) ^ " entries");
      ER.check_is (name ^ ": cmon z7") (ER.proves ctxt "cmon z7") "proved";
      ER.check_is (name ^ ": domain Extra") (ER.proves ctxt "domain Extra") "proved"
    end);
\<close>


section \<open>A merge with a parent that has deleted the entailment (35, 32.6)\<close>

text \<open>Catches: an entailment that comes back to the search but not to activation, or without
  its record, so that the beginning of the merge does not walk the entry cyc Z7 of the parent
  that deleted it; a result that depends on the order of the parents.\<close>

ML \<open>
  val _ = ER.note "== a merge with a parent that has deleted the entailment";
  val cc = ER.thm "cc" and cyc_Z7 = ER.thm "cyc_Z7";
  val has = ER.child "Entailment_Registration_Has" [ER.base] (ER.declared "concept_intro" cc);
  val deleted =
    ER.child "Entailment_Registration_Deleted" [has]
      (ER.declared "concept_intro del" cc #> ER.declared "concept_intro" cyc_Z7);
  val has2 =
    ER.child "Entailment_Registration_Has2" [ER.base] (ER.declared "concept_extraction" cc);
  val _ =
    ER.check "the parent that deleted it: no entailment, no row, domain Extra not proved"
      (is_none (ER.distance deleted ER.cyc ER.cmon) andalso null (ER.rows_of deleted ER.cyc) andalso
        ER.proves (Proof_Context.init_global deleted) "domain Extra" = "not proved");
  val _ =
    [("deleted, has", "Entailment_Registration_DH", [deleted, has2]),
     ("has, deleted", "Entailment_Registration_HD", [has2, deleted])]
    |> List.app (fn (name, theory_name, parents) =>
      let val thy = ER.child theory_name parents I in
        ER.check (name ^ ": the entailment and its row back")
          (ER.distance thy ER.cyc ER.cmon = SOME 1 andalso
            eq_list (op aconv) (ER.rows_of thy ER.cyc, [Concept_Reasoner.rule_prop cc]) andalso
            Concept_Reasoner.index_agrees thy);
        ER.check_is (name ^ ": its record back, the entry cyc Z7 walked: domain Extra")
          (ER.proves (Proof_Context.init_global thy) "domain Extra") "proved"
      end);
\<close>


section \<open>A registered path shorter than that of the definitions (30)\<close>

text \<open>Catches: the search reading the distance of the definitions, 3, where a path through the
  registered entailment k4kb is shorter, 2; the theorem along that path not built, or stating
  another proposition than the definitional one (the ruling, C1).\<close>

ML \<open>
  val _ = ER.note "== a registered path shorter than that of the definitions";
  val k4 = \<^const_name>\<open>k4\<close> and k1 = \<^const_name>\<open>k1\<close>;
  val _ =
    ER.check "the definitions alone: k4 to k1, 3" (ER.distance ER.base k4 k1 = SOME 3);
  val _ =
    ER.check_is "the definitions alone: match_rule's concept distance from k4 R to k1 R"
      (string_of_int (#1 (ER.matched (ER.handed ER.base ["k4 R"]) "k4" "k1"))) "3";
  val thy = ER.declared "concept_intro" (ER.thm "k4kb") ER.base;
  val ctxt = ER.handed thy ["k4 R"];
  val _ =
    ER.check "k4kb registered: k4 to k1, 2; the definitions still say 3"
      (ER.distance thy k4 k1 = SOME 2 andalso
        Option.map #distance (Concept_Package.entailment thy k4 k1) = SOME 3);
  val (d, concludes) = ER.matched ctxt "k4" "k1";
  val _ = ER.check_is "k4kb registered: match_rule's concept distance" (string_of_int d) "2";
  val _ =
    ER.check "k4kb registered: the rule that match_rule makes along the path concludes k1 R"
      concludes;
  val _ =
    ER.check "k4kb registered: the theorem of the path is k4 ?S ==> k1 ?S"
      (ER.shape thy
        (Lazy.force (#entailment (the (Concept_Package.entailment_in_search thy k4 k1)))) =
        SOME (k4, k1));
  val _ = ER.check_is "k4kb registered: k4 R in hand, k1 R" (ER.proves ctxt "k1 R") "proved";
\<close>


section \<open>A merge that makes the closure again (30)\<close>

text \<open>Catches: a merge of two parents with different lists of entailments, one of which has
  deleted an entailment, that keeps the closure of one side, or joins the closures, instead of
  making it again from the union of the lists: what the search reads would differ from a theory
  that registers the union.\<close>

ML \<open>
  val _ = ER.note "== a merge that makes the closure again";
  val concepts =
    [ER.fin_domain, \<^const_name>\<open>domain\<close>, ER.division, ER.field, ER.cyc, ER.cmon];
  fun register name = ER.declared "concept_intro" (ER.thm name);
  fun delete name = ER.declared "concept_intro del" (ER.thm name);
  val with_cc = ER.child "Entailment_Registration_Close_C" [ER.base] (register "cc");
  val deleted =
    ER.child "Entailment_Registration_Close_D" [with_cc] (register "fd" #> delete "cc");
  val other = ER.child "Entailment_Registration_Close_O" [ER.base] (register "mc");
  val union =
    ER.child "Entailment_Registration_Close_U" [ER.base] (register "fd" #> register "mc");
  val expected = ER.search_view union concepts;
  val _ =
    ER.check "the union in one theory: fin_domain to field 1, cmon to cyc 1, cyc to cmon none"
      (ER.distance union ER.fin_domain ER.field = SOME 1 andalso
        ER.distance union ER.cmon ER.cyc = SOME 1 andalso
        is_none (ER.distance union ER.cyc ER.cmon));
  val _ =
    ER.check "neither parent reads what the union reads"
      (ER.search_view deleted concepts <> expected andalso
        ER.search_view other concepts <> expected);
  val _ =
    [("deleted, other", "Entailment_Registration_Close_DO", [deleted, other]),
     ("other, deleted", "Entailment_Registration_Close_OD", [other, deleted])]
    |> List.app (fn (name, theory_name, parents) =>
      ER.check (name ^ ": the search reads what it reads in the theory that registers the union")
        (ER.search_view (ER.child theory_name parents I) concepts = expected));
\<close>


section \<open>Block layers (32.7) and the export of a block (38.1)\<close>

text \<open>Catches: the layer of the block of cyc, which has cyc S, not completed for the
  entailment cc declared there (level_registration, complete_layer), so that the item domain
  Extra that the row of cc gives on S is missing from the layer, or put into the theory; a lemma
  cmon S proved in a block that assumes cyc S, whose export is exactly cyc ?S ==> cmon ?S, not
  registered as an entailment, by either attribute or by a declaration after the block (38.1);
  cc declared in that block registered as an entailment, although the theory gets it with the
  assumption of the block as a premise (32.7).\<close>

ML \<open>
  val _ = ER.note "== block layers and the export of a block";
  val cc = ER.thm "cc";
  val (res, _) = ER.in_block ER.base "context cyc\nbegin";
  val in_cyc = Exn.release res;
  val _ =
    ER.check_is "the block of cyc, before cc: domain Extra" (ER.proves in_cyc "domain Extra")
      "not proved";
  val (res, warnings) = ER.in_block ER.base "context cyc\nbegin\ndeclare cc [concept_intro]";
  val after = Exn.release res;
  val after_thy = Proof_Context.theory_of after;
  val _ =
    ER.check "cc declared in the block of cyc: an entailment of the theory, its row, no warning"
      (null warnings andalso ER.registered after_thy ER.cyc ER.cmon andalso
        eq_list (op aconv) (ER.rows_of after_thy ER.cyc, [Concept_Reasoner.rule_prop cc]));
  val _ =
    ER.check_is "cc declared in the block of cyc: the layer, domain Extra"
      (ER.proves after "domain Extra") "proved";
  val _ =
    ER.check_is "cc declared in the block of cyc: the theory, domain Extra"
      (ER.proves (Proof_Context.init_global after_thy) "domain Extra") "not proved";
  val assuming = "context fixes S :: \"'a monoid\" assumes s: \"cyc S\"\nbegin\n";
  val proof = "\"cmon S\"\n  by (rule cc [OF s])\nend";
  val exported =
    [("concept_intro on the lemma", assuming ^ "lemma cm_S [concept_intro]: " ^ proof),
     ("concept_extraction on the lemma", assuming ^ "lemma cm_S [concept_extraction]: " ^ proof),
     ("concept_intro declared after the block",
      assuming ^ "lemma cm_S: " ^ proof ^ "\ndeclare cm_S [concept_intro]")];
  val _ = exported |> List.app (fn (name, text) =>
    let
      val (res, warnings) = ER.run ER.base text;
      val thy = Exn.release res;
    in
      ER.check (name ^ ": the theorem of the theory is cyc ?S ==> cmon ?S")
        (Concept_Reasoner.rule_prop (Global_Theory.get_thm thy "cm_S") aconv
          Concept_Reasoner.rule_prop cc);
      ER.check (name ^ ": an entailment of the theory, its row, no rule that the search reads, " ^
          "no warning")
        (null warnings andalso ER.registered thy ER.cyc ER.cmon andalso
          ER.distance thy ER.cyc ER.cmon = SOME 1 andalso
          eq_list (op aconv) (ER.rows_of thy ER.cyc, [Concept_Reasoner.rule_prop cc]) andalso
          null (ER.searched thy));
      ER.check_is (name ^ ": cyc R in hand, domain Extra")
        (ER.proves (ER.handed thy ["cyc R"]) "domain Extra") "proved"
    end);
  val (res, warnings) = ER.run ER.base (assuming ^ "declare cc [concept_intro]\nend");
  val thy = Exn.release res;
  val _ =
    ER.check ("cc declared in a block that assumes cyc S: no entailment, one rule that the " ^
        "search reads, with the assumption as a premise, no warning")
      (null warnings andalso not (ER.registered thy ER.cyc ER.cmon) andalso
        (case ER.searched thy of
          [prop] => length (Logic.strip_imp_prems prop) = 2
        | _ => false));
\<close>

end
