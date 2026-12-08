theory Facts_Test
  imports Closing_Test
begin

text \<open>The facts in hand in a closing.  No rule of the simplifier is made of a fact (the owner's
  decision of 2026-12-03).  The ready-made simplifier looks the condition up as written, then
  runs asm_full_simp_tac on its subgoal: there HOL's unsafe solver holds the facts of the lookup
  table among its premises, after those of its simplifier (Concept_Search.with_facts_in_hand),
  so a fact in hand proves a condition of a rule that the simplifier tries, and at the end the
  lookup is tried on what the simplification leaves.  rewriting_and_lookup rewrites the
  condition in the closing simpset of the call, where no solver holds the facts, and looks up
  what is left.

  The concept kf and its constants are this theory's own.  The rule kq_kf leaves its argument as
  its condition: the goal kf (kq Q) asks for the condition Q.  The facts in hand of a case are
  stated in a context of its own, made from that of the proof as the assumptions of a statement
  are, so that they come in through the hook of the lookup table.

  Everything is written to facts_test.out in this directory, each line at once; an error is
  written instead of failing the theory, and the checks at the end then fail.\<close>

concept 'a kf = kfv :: 'a

axiomatization kq :: "bool \<Rightarrow> 'a kf"
    and ff :: "nat \<Rightarrow> nat"
    and fg :: "nat \<Rightarrow> nat"
    and fA :: "nat set"
    and fP :: "nat \<Rightarrow> bool"
    and fR :: bool
    and fK :: "nat \<Rightarrow> nat set"
    and fgh :: "nat \<Rightarrow> nat \<Rightarrow> bool"
    and fhq :: "nat \<Rightarrow> nat"
    and fhr :: "nat \<Rightarrow> nat"
  where kq_kf: "Q \<Longrightarrow> kf (kq Q)"
    and ffg: "y \<in> fA \<Longrightarrow> ff y = fg y"
    and fhq_fhr: "fgh G h \<Longrightarrow> fhq h = fhr G"

declare kq_kf [concept_intro]

ML \<open>
structure FT =
struct

structure I = Concept_Reasoner;


(** the output **)

val out_path =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "facts_test.out");

val lines = Unsynchronized.ref ([]: string list);

(*the file is written again after every line: a later failure loses nothing*)
fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

(*a case that must not stop the theory: its error is written instead*)
fun guarded label f =
  \<^try>\<open>f () catch exn => out (label ^ ": ERROR " ^ Runtime.exn_message exn)\<close>;


(** the cases **)

(*ctxt with these facts in hand, stated as the assumptions of a statement are: they come in
  through the hook, and they are assumptions of the context*)
fun stating props ctxt =
  ctxt
  |> Proof_Context.set_stmt true
  |> Proof_Context.add_assms_cmd Assumption.assume_export
      [((Binding.empty, []), map (rpair []) props)]
  |> #2
  |> Proof_Context.restore_stmt ctxt;

val simplifier = Concept_Search.simplifier (SOME 400);
val former = Concept_Search.rewriting_and_lookup NONE (SOME 400);
val lookup = Concept_Search.lookup_only;

(*found: whether a derivation was found; conditions: those for the user; hyps_ok: the
  hypotheses of the theorem that prove makes of it are assumptions of the context*)
type seen = {found: bool, conditions: string list, hyps_ok: bool};

val results = Unsynchronized.ref ([]: (string * seen) list);

fun hyps_ok ctxt th =
  subset (op aconv) (Thm.hyps_of th, map Thm.term_of (Assumption.all_assms_of ctxt));

(*a search for kf (kq c) with the closing; a derivation found is proved*)
fun search_case label closing ctxt c =
  guarded label (fn () =>
    let
      val goal = S.goal ctxt ("kf (kq (" ^ c ^ "))");
      val r =
        Timeout.apply (Time.fromSeconds 300)
          (Concept_Search.search {max_distance = NONE, closing = closing} ctxt) goal;
      val _ = out (label ^ ": " ^ S.result ctxt r);
      val seen =
        (case r of
          I.Found {value, ...} =>
            {found = true,
             conditions = map (S.show ctxt) (#conditions (Concept_Search.tidy ctxt value)),
             hyps_ok = hyps_ok ctxt (Concept_Search.prove ctxt value)}
        | I.Failed _ => {found = false, conditions = [], hyps_ok = true});
      val _ = if #hyps_ok seen then () else out "  HYPOTHESES OUTSIDE THE CONTEXT";
    in Unsynchronized.change results (cons (label, seen)) end);

fun run_all ctxt =
  let
    val with_ffg = Simplifier.add_simp @{thm ffg} ctxt;
    val counter = stating ["x \<in> fA", "fP (ff x)"] with_ffg;
    val second = stating ["x \<in> fA", "fP (fg x)"] with_ffg;
    val equation = stating ["a = b", "fP b"] ctxt;
    val premise = stating ["fR \<Longrightarrow> x \<in> fA", "fR"] ctxt;
    val universal = stating ["\<forall>i. finite (fK i)"] ctxt;
    val with_fhq = stating ["fgh G2 h"] (Simplifier.add_simp @{thm fhq_fhr} ctxt);
  in
    (*The measured counter-case (row 1 of the facts report, "decided"): a + 0 becomes x, and
      x \<in> fA in hand proves the condition of the simp rule ffg (HOL's unsafe solver holds the
      facts in hand), so ff x becomes fg x; nothing is in hand in the form fP (fg x): left.  Its
      twin, the condition literally the fact fP (ff x), is closed by the first step, the lookup
      as written; asm_full_simp_tac alone would rewrite it to fP (fg x) too.  In the former
      scheme no solver holds the facts: the condition of ffg is not proved, ff x stays, and
      fP (ff x) is looked up: closed*)
    search_case "the counter-case" simplifier counter "fP (ff (x + 0))";
    search_case "the counter-case, its twin" simplifier counter "fP (ff x)";
    search_case "the counter-case, the former scheme" former counter "fP (ff (x + 0))";
    (*Row 2: fP (fg x) in hand; x \<in> fA in hand proves the condition of ffg as above, the
      condition becomes fP (fg x), and the lookup at the end finds it: closed.  The former scheme
      leaves fP (ff x), which is not in hand: left*)
    search_case "the second measured case" simplifier second "fP (ff (x + 0))";
    search_case "the second measured case, the former scheme" former second "fP (ff (x + 0))";
    (*An equation in hand: a + 0 = b becomes a = b, which the lookup at the end finds: closed.
      No rule is made of a fact (the owner's decision of 2026-12-03), so the equation rewrites
      nothing: fP a, with fP b in hand, is left*)
    search_case "an equation in hand closes its own form" simplifier equation "a + 0 = b";
    search_case "an equation in hand rewrites nothing" simplifier equation "fP a";
    (*fR \<Longrightarrow> x \<in> fA in hand with fR: the lookup table holds no form of a fact with a premise
      (lookup_parts keeps the parts that are propositions of HOL), so nothing in hand gives
      x \<in> fA: left*)
    search_case "a fact with a premise" simplifier premise "x \<in> fA";
    (*\<forall>i. finite (fK i) in hand is in the table as finite (fK ?i): finite (fK a \<union> {}) becomes
      finite (fK a), which the lookup at the end finds; the lookup alone, on the condition as
      written, does not*)
    search_case "a fact with a schematic variable" simplifier universal "finite (fK a \<union> {})";
    search_case "a fact with a schematic variable, lookup only" lookup universal
      "finite (fK a \<union> {})";
    (*The order of what HOL's unsafe solver resolves with: the premises of its simplifier, then
      the facts in hand (the owner's decision of 2026-12-04).  The simp rule fhq_fhr has G in
      its condition and on its right side alone; fgh G2 h is in hand, and fgh G1 h is a premise
      in force with fP (fhr G1).  The premise in force instantiates G: fhq h becomes fhr G1, and
      the premise fP (fhr G1) closes the condition.  With the facts in hand first, fhq h became
      fhr G2 and the condition was left.  Its twin, where the fact in hand alone gives the
      term: closed in either order*)
    search_case "a premise in force and a fact in hand give a variable of a simp rule"
      simplifier (C.assuming with_fhq ["fgh G1 h", "fP (fhr G1)"]) "fP (fhq h)";
    search_case "a fact in hand alone gives a variable of a simp rule"
      simplifier (C.assuming with_fhq ["fP (fhr G2)"]) "fP (fhq h)"
  end;

(*the checks; each fails the theory*)
fun check () =
  let
    fun seen label =
      (case AList.lookup (op =) (! results) label of
        SOME r => r
      | NONE => error ("Failed check: no result for " ^ label));
    fun expect name b = if b then () else error ("Failed check: " ^ name);
    fun found_with label conditions =
      let val r = seen label
      in expect label (#found r andalso #conditions r = conditions andalso #hyps_ok r) end;
  in
    found_with "the counter-case" ["fP (ff (x + 0))"];
    found_with "the counter-case, its twin" [];
    found_with "the counter-case, the former scheme" [];
    found_with "the second measured case" [];
    found_with "the second measured case, the former scheme" ["fP (ff (x + 0))"];
    found_with "an equation in hand closes its own form" [];
    found_with "an equation in hand rewrites nothing" ["fP a"];
    found_with "a fact with a premise" ["x \<in> fA"];
    found_with "a fact with a schematic variable" [];
    found_with "a fact with a schematic variable, lookup only" ["finite (fK a \<union> {})"];
    found_with "a premise in force and a fact in hand give a variable of a simp rule" [];
    found_with "a fact in hand alone gives a variable of a simp rule" []
  end;

end
\<close>

text \<open>One proof; the cases run one after the other, the checks at the end, in one command: two
  diagnostic commands run side by side.  A failed check fails the proof.\<close>

lemma
  fixes x a b G1 G2 h :: nat
  shows True
proof -
  ML_val \<open>(FT.run_all \<^context>; FT.check ())\<close>
  show ?thesis ..
qed

end
