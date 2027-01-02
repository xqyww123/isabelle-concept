theory Marks_Test
  imports Concept.Concept
begin

text \<open>Zone D's reading of marks of implicit structures at stage -200 (marks plan 3, 4, 7;
  ruling concept_D_marks_reading_team_2026-12-07).  Every failed check fails the build.\<close>

ML \<open>
fun check name b = if b then () else error ("Marks_Test: failed: " ^ name);
(*the commands of a text run on a theory, its positions from pos: the error, if any*)
fun run_from pos thy text =
  (case Exn.result (fn () =>
      fold Toplevel.command_exception
        (Outer_Syntax.parse_text thy (K {skip_theory = false, theory = thy}) pos text)
        (Toplevel.make_state (SOME (Context.Theory thy)))) () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));
val run = run_from Position.none;
\<close>

concept 'a mon = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"
concept 'a grp = "'a mon" + inv :: "'a \<Rightarrow> 'a" + assumes triv2: "True"
concept 'a cgrp = "'a grp" + assumes comm: "True"
type_synonym 'a g2 = "'a cgrp"

context mon begin
notation mult (infixl \<open>\<otimes>\<close> 70)
end

context cgrp begin
definition cm :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<odot>\<close> 65) where "cm x y = mult x y"
end


section \<open>Step 1: the concept of a written type, the forms of marks, the slot\<close>

ML \<open>
val ctxt = \<^context>;
fun concept_of s = Concept_Notation.concept_of_written_type ctxt (Syntax.parse_typ ctxt s);
val _ = check "the type of a concept" (concept_of "'a grp" = SOME "Marks_Test.grp");
val _ = check "the type of a refinement, an abbreviation" (concept_of "'a cgrp" = SOME "Marks_Test.cgrp");
val _ = check "a user's synonym: the owner after expansion" (concept_of "'a g2" = SOME "Marks_Test.grp");
val _ = check "not a concept type" (concept_of "'a grp set" = NONE andalso concept_of "nat" = NONE);
\<close>

lemma fixes G :: "'a grp" (structure) shows True
proof -
  ML_val \<open>
    val _ = check "a variable with (structure) enters the slot"
      (case map #term (#outer (Proof_Context.marks_of \<^context>)) of
        [Const ("Marks_Test.grp", _) $ Free ("G", _)] => true
      | _ => false);
  \<close>
  show ?thesis ..
qed

lemma fixes M :: "'a cgrp" structure "M" :: "'a cgrp" shows True
proof -
  ML_val \<open>
    val _ = check "a structure clause enters the slot with the concept its type names"
      (case map #term (#outer (Proof_Context.marks_of \<^context>)) of
        [Const ("Marks_Test.cgrp", _) $ Free ("M", _)] => true
      | _ => false);
  \<close>
  show ?thesis ..
qed

lemma fixes G :: "'a grp" assumes "grp G" (structure) shows True
proof -
  ML_val \<open>
    val _ = check "a marked assumption enters the slot"
      (case map #term (#outer (Proof_Context.marks_of \<^context>)) of
        [Const ("Marks_Test.grp", _) $ Free ("G", _)] => true
      | _ => false);
  \<close>
  show ?thesis ..
qed

ML \<open>
val thy = \<^theory>;
fun error_of text = run thy text;
val _ = check "a structure clause whose type is no concept type"
  (error_of "lemma structure \"H\" :: \"'a set\" shows True by simp" =
    SOME "The structure \"H\" must have a concept type, but its type is \"'a set\"\nAt command \"lemma\"");
val _ = check "a structure clause without a type"
  (error_of "lemma structure \"G\" shows True by simp" =
    SOME "The structure \"G\" must be annotated with a concept type\nAt command \"lemma\"");
val _ = check "a marked proposition that is no concept fact"
  (error_of "lemma assumes \"finite M\" (structure) shows True by simp" =
    SOME "The term \"finite M\" marked as an implicit structure must be a concept fact\nAt command \"lemma\"");
val _ = check "a mark written in a term on what is no concept fact"
  (error_of "lemma \"finite M \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\" by simp" =
    SOME "The term \"finite M\" marked as an implicit structure must be a concept fact\nAt command \"lemma\"");
val _ = check "an annotation that is no concept fact"
  (error_of "term \"x \<lbrakk>structure: finite M\<rbrakk>\"" =
    SOME "The term \"finite M\" written in \"\<lbrakk>structure: \<dots>\<rbrakk>\" must be a concept fact\nAt command \"term\"");
\<close>

section \<open>Step 2: sources whose structure type is known before inference\<close>

ML \<open>
fun reads ctxt s e = Syntax.read_term ctxt s aconv Syntax.read_term ctxt e;
fun reads_prop ctxt s e = Syntax.read_prop ctxt s aconv Syntax.read_prop ctxt e;
fun print ctxt t = Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term ctxt) t);
(*t prints as s, and s reads back as t*)
fun prints ctxt s t =
  let val printed = print ctxt t in
    check ("prints " ^ quote s ^ ", got " ^ quote printed) (printed = s);
    check ("reads back " ^ quote s) (Syntax.read_term (Variable.declare_term t ctxt) s aconv t)
  end;
\<close>

lemma fixes G H :: "'a grp" assumes "grp G" (structure) and "grp H" (structure) shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "two marks on the same type: the first written wins"
      (reads ctxt "(x::'a) \<otimes> y" "mon.mult (grp.mon G) (x::'a) y");
    val _ = check "the other one by its structure"
      (reads ctxt "(x::'a) \<otimes>\<^bsub>H\<^esub> y" "mon.mult (grp.mon H) (x::'a) y");
    val _ = check "a statement mark of the text read comes before the outer marks"
      (reads_prop ctxt "grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = y"
        "grp H \<Longrightarrow> mon.mult (grp.mon H) (x::'a) y = y");
  \<close>
  {
    fix K :: "'a grp"
    assume "grp K" (structure)
    ML_val \<open>
      val ctxt = \<^context>;
      val _ = check "a mark of the current proof block comes before the statement's"
        (reads ctxt "(x::'a) \<otimes> y" "mon.mult (grp.mon K) (x::'a) y");
      val _ = check "and before a mark of the text read"
        (reads_prop ctxt "grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = y"
          "grp H \<Longrightarrow> mon.mult (grp.mon K) (x::'a) y = y");
    \<close>
  }
  show ?thesis ..
qed

text \<open>A mark in the statement of use_concept governs its proof and the text after it, to the end of
  the proof block (3.6).\<close>

ML \<open>
(*the variables of the marks of the block and of those outside*)
fun marked ctxt =
  let
    val {block, outer, ...} = Proof_Context.marks_of ctxt;
    val variables = maps (fn {term, ...}: Proof_Context.mark => map #1 (Term.add_frees term []));
  in (variables block, variables outer) end;
\<close>

lemma fixes G H K :: "'a grp" assumes G: "grp G" and H: "grp H" and K: "grp K"
  shows "mon.mult (grp.mon G) x (y::'a) = x \<otimes>\<^bsub>G\<^esub> y"
proof -
  {
    use_concept "grp G \<lbrakk>structure\<rbrakk>" by (rule G)
    have "(x::'a) \<otimes> y = mon.mult (grp.mon G) x y" by (rule refl)
    use_concept h: "grp H \<lbrakk>structure\<rbrakk>" and k: "grp K \<lbrakk>structure\<rbrakk>"
    proof -
      ML_val \<open>
        val _ = check "in the proof of use_concept, as in that of have: the marks of the block, then its own"
          (marked \<^context> = ([], ["G", "H", "K"]));
      \<close>
      show "grp H" by (rule H)
      show "grp K" by (rule K)
    qed
    ML_val \<open>
      val _ = check "after several use_concept: the first written wins"
        (reads \<^context> "(x::'a) \<otimes> y" "mon.mult (grp.mon G) (x::'a) y");
      val _ = check "each mark once, in writing order" (marked \<^context> = (["G", "H", "K"], []));
    \<close>
    {
      ML_val \<open>
        val _ = check "in a block inside"
          (reads \<^context> "(x::'a) \<otimes> y" "mon.mult (grp.mon G) (x::'a) y");
      \<close>
    }
  }
  ML_val \<open>
    val _ = check "not after the end of the block" (marked \<^context> = ([], []));
  \<close>
  show ?thesis ..
qed

text \<open>A type variable that only the statement has, with its sort, is fixed in the text after it.\<close>

concept_instance zgrp: "'a::zero grp"
  where carrier = "{0}" mult = "\<lambda>x y. 0" inv = "\<lambda>x. 0" by -

lemma True
proof -
  use_concept z: "grp (zgrp :: 'a::zero grp) \<lbrakk>structure\<rbrakk>"
  proof -
    have "(x::'a) \<otimes> y = mon.mult (grp.mon zgrp) x y" by (rule refl)
    show "grp (zgrp :: 'a grp)" by (rule zgrp)
  qed
  have "(x::'a) \<otimes> y = mon.mult (grp.mon zgrp) x y" by (rule refl)
  have "grp (zgrp :: 'b::zero grp)" by (rule z)
  show ?thesis ..
qed

context grp
begin
lemma fixes H :: "'a grp" assumes "grp H" (structure) shows True
proof -
  ML_val \<open>
    val _ = check "a mark comes before the structure of the block"
      (reads \<^context> "(x::'a) \<otimes> y" "mon.mult (grp.mon H) (x::'a) y");
  \<close>
  show ?thesis ..
qed
end

lemma fixes G :: "'a grp" assumes "grp G" (structure) and "cgrp G" (structure) shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "two concepts on one structure are one source: the refinement's own symbol"
      (reads ctxt "(x::'a) \<odot> y" "cgrp.cm G (x::'a) y");
    val _ = check "and the owner's"
      (reads ctxt "(x::'a) \<otimes> y" "mon.mult (grp.mon G) (x::'a) y");
    val _ = check "a symbol with its structure written"
      (reads ctxt "(x::'a) \<odot>\<^bsub>G\<^esub> y" "cgrp.cm G (x::'a) y");
  \<close>
  show ?thesis ..
qed

lemma fixes G :: "'a grp" structure "G" :: "_ mon" shows True
proof -
  ML_val \<open>
    val _ = check "a structure read by the concept of a major parent goes through its view"
      (reads \<^context> "(x::'a) \<otimes> y" "mon.mult (grp.mon G) (x::'a) y");
  \<close>
  show ?thesis ..
qed

lemma fixes G :: "'a grp" assumes "grp G" (structure) shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val here = Protocol_Message.clean_output (Position.here (#pos (hd (#outer (Proof_Context.marks_of ctxt)))));
    val msg =
      (case Exn.result (fn () => Syntax.read_term ctxt "inv x = y") () of
        Exn.Res _ => "(none)"
      | Exn.Exn exn => Protocol_Message.clean_output (Runtime.exn_message exn));
    val _ = check "B7 with the mark in the line of its candidate"
      (msg = cat_lines
        ["Ambiguous name \"inv\"",
         "Candidates:",
         "  grp.inv G           : 'a \<Rightarrow> 'a                    (from \"grp G\"" ^ here ^ ")",
         "  Hilbert_Choice.inv  : (?'a \<Rightarrow> ?'b) \<Rightarrow> ?'b \<Rightarrow> ?'a    (without a structure)",
         "Please annotate \"inv\" with its type"]);
  \<close>
  show ?thesis ..
qed

context fixes G :: "'a grp" (structure)
begin
ML \<open>
val _ = check "the alias warning in a context with a mark"
  (is_some (Concept_Notation.alias_warning_text \<^context>
    {kind = Markup.constantN, binding = Binding.name "inv", name = "Hilbert_Choice.inv"}));
\<close>
end

section \<open>Step 3: structures whose type is not known before inference\<close>

ML \<open>
val ctxt = \<^context>;
fun message f = (case Exn.result f () of
    Exn.Res _ => "(none)"
  | Exn.Exn exn => Protocol_Message.clean_output (Runtime.exn_message exn));
val _ = check "a mark on a structure without a declared type"
  (reads_prop ctxt "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = y \<otimes> x"
    "grp G \<Longrightarrow> mon.mult (grp.mon G) (x::'a) y = mon.mult (grp.mon G) y x");
val _ = check "a mark by the concept of a major parent: the view goes on the copy"
  (reads_prop ctxt "grp G \<Longrightarrow> mon G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "grp G \<Longrightarrow> mon (grp.mon G) \<Longrightarrow> mon.mult (grp.mon G) (x::'a) y = z");
val _ = check "two concepts on one undeclared structure are one source"
  (reads_prop ctxt "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> cgrp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<odot> y = x \<otimes> z"
    "grp G \<Longrightarrow> cgrp G \<Longrightarrow> cgrp.cm G x y = mon.mult (grp.mon G) x z");
val _ = check "two undeclared marks of one concept: the type does not decide"
  (message (fn () => Syntax.read_prop ctxt "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<otimes> y = z") =
    cat_lines
     ["Ambiguous notation \"\<otimes>\"",
      "Candidates:",
      "  mon.mult (grp.mon G)  : ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a    (from \"grp G\")",
      "  mon.mult (grp.mon H)  : ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a    (from \"grp H\")",
      "Please annotate an operand with its type"]);
val _ = check "B7 for a name over a copy"
  (message (fn () => Syntax.read_prop ctxt "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> inv x = y") =
    cat_lines
     ["Ambiguous name \"inv\"",
      "Candidates:",
      "  grp.inv G           : ?'a \<Rightarrow> ?'a                  (from \"grp G\")",
      "  Hilbert_Choice.inv  : (?'a \<Rightarrow> ?'b) \<Rightarrow> ?'b \<Rightarrow> ?'a    (without a structure)",
      "Please annotate \"inv\" with its type"]);
\<close>

section \<open>Step 4: scopes: marks under binders, annotations, brackets\<close>

context grp
begin
definition twin :: "'a grp" where "twin = \<S>"
end

ML \<open>
val ctxt = \<^context>;
(*the marks that a check hands back*)
fun marks_of_prop ctxt s =
  map #1 (#2 (Syntax.check_terms_marks ctxt [Type.constraint propT (Syntax.parse_prop ctxt s)]));
val _ = check "a mark whose scope a binder limits reads its bound variable"
  (reads_prop ctxt "\<forall>M::'a grp. grp M \<lbrakk>structure\<rbrakk> \<longrightarrow> (x::'a) \<otimes> y = y \<otimes> x"
    "\<forall>M::'a grp. grp M \<longrightarrow> mon.mult (grp.mon M) (x::'a) y = mon.mult (grp.mon M) y x");
val _ = check "and is not handed back"
  (null (marks_of_prop ctxt "\<forall>M::'a grp. grp M \<lbrakk>structure\<rbrakk> \<longrightarrow> (x::'a) \<otimes> y = y \<otimes> x"));
val _ = check "a mark under a binder before a mark of the whole statement"
  (reads_prop ctxt
    "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (\<forall>M::'a grp. grp M \<lbrakk>structure\<rbrakk> \<longrightarrow> (x::'a) \<otimes> y = z) \<and> (x::'a) \<otimes> y = z"
    "grp G \<Longrightarrow> (\<forall>M::'a grp. grp M \<longrightarrow> mon.mult (grp.mon M) (x::'a) y = z) \<and> mon.mult (grp.mon G) x y = z");
val _ = check "only the mark of the whole statement is handed back"
  (case marks_of_prop ctxt
      "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (\<forall>M::'a grp. grp M \<lbrakk>structure\<rbrakk> \<longrightarrow> (x::'a) \<otimes> y = z) \<and> (x::'a) \<otimes> y = z" of
    [Const ("Marks_Test.grp", _) $ Free ("G", _)] => true
  | _ => false);
val _ = check "two marks under one run of binders: the first written, not the first bound"
  (reads_prop ctxt
    "\<And>(G::'a grp) (H::'a grp). grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> R G H ((x::'a) \<otimes> y)"
    "\<And>(G::'a grp) (H::'a grp). grp H \<Longrightarrow> grp G \<Longrightarrow> R G H (mon.mult (grp.mon H) (x::'a) y)");
val _ = check "two marks under one run of binders with written types: the first written, bound first"
  (reads_prop ctxt
    "\<And>(G::'a grp) (H::'a grp). grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> R G H ((x::'a) \<otimes> y)"
    "\<And>(G::'a grp) (H::'a grp). grp G \<Longrightarrow> grp H \<Longrightarrow> R G H (mon.mult (grp.mon G) (x::'a) y)");
val _ = check "two marks under one run of binders written without types, as parsed"
  (Syntax.read_prop ctxt (Syntax.implode_input
      \<open>\<And>G H. grp (G::'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp (H::'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> R G H ((x::'a) \<otimes> y)\<close>)
    aconv Syntax.read_prop ctxt
      "\<And>(G::'a grp) (H::'a grp). grp G \<Longrightarrow> grp H \<Longrightarrow> R G H (mon.mult (grp.mon G) (x::'a) y)");
val _ = check "the inner scope first"
  (reads_prop ctxt
    "\<And>G::'a grp. grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (\<And>H::'a grp. grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> R ((x::'a) \<otimes> y))"
    "\<And>G::'a grp. grp G \<Longrightarrow> (\<And>H::'a grp. grp H \<Longrightarrow> R (mon.mult (grp.mon H) (x::'a) y))");
(*a mark inside a binder about an outer one: its structure at the type of the outer binder (R6.1)*)
val _ = check "a mark on an outer bound variable, under a binder of another type"
  (reads_prop ctxt
    "\<And>G::'a grp. grp G \<Longrightarrow> (\<And>H::'b grp. grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> R H ((x::'a) \<otimes> y))"
    "\<And>G::'a grp. grp G \<Longrightarrow> (\<And>H::'b grp. grp G \<Longrightarrow> R H (mon.mult (grp.mon G) (x::'a) y))");
val _ = check "an annotation governs its term"
  (reads ctxt "f ((x::'a) \<otimes> y \<lbrakk>structure: grp G\<rbrakk>)" "f (mon.mult (grp.mon G) (x::'a) y)");
val _ = check "and nothing else"
  (let
    val msg = message (fn () =>
      Syntax.read_term ctxt "f ((x::'a) \<otimes> y \<lbrakk>structure: grp G\<rbrakk>) ((u::'a) \<otimes> v)");
  in String.isPrefix "Notation \"\<otimes>\" cannot be resolved: no implicit structure here provides it" msg end);
val _ = check "a bracket: a binder of the same name in the term does not take its structure"
  (let val ctxt' = Proof_Context.read_bracket [("G", SOME "'a grp")] ctxt
  in reads ctxt' "\<lambda>G::nat. carrier" "\<lambda>H::nat. mon.carrier (grp.mon (G::'a grp))" end);
val _ = check "a bracket whose structure a binder binds: of level 1, the first of its run"
  (let
    val ctxt' = Proof_Context.read_bracket [("G", SOME "'a grp")] ctxt;
    val t = Syntax.parse_prop ctxt' "grp (K::'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z";
    fun close x t = Logic.all_const dummyT $ Abs (x, dummyT, Term.abstract_over (Free (x, dummyT), t));
  in
    Syntax.check_prop ctxt' (close "G" (close "K" t)) aconv
      Syntax.read_prop ctxt "\<And>(G::'a grp) (K::'a grp). grp K \<Longrightarrow> mon.mult (grp.mon G) (x::'a) y = z"
  end);
\<close>

lemma fixes G :: "'a grp" assumes "grp G" (structure) shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val s = "\<forall>M::nat grp. grp M \<lbrakk>structure\<rbrakk> \<longrightarrow> grp (twin :: 'a grp) \<lbrakk>structure\<rbrakk> \<longrightarrow> (x::'a) \<otimes> y = z";
    val _ = check "a mark whose structure has a candidate on a bound variable: limited by the binder"
      (null (marks_of_prop ctxt s));
    val _ = check "even where the types choose another candidate"
      (reads_prop ctxt s
        "\<forall>M::nat grp. grp M \<longrightarrow> grp (grp.twin G) \<longrightarrow> mon.mult (grp.mon (grp.twin G)) (x::'a) y = z");
    val _ = check "an annotation comes before the marks of the context"
      (reads ctxt "f ((x::'a) \<otimes> y \<lbrakk>structure: grp (H::'a grp)\<rbrakk>) (x \<otimes> y)"
        "f (mon.mult (grp.mon H) (x::'a) y) (mon.mult (grp.mon G) x y)");
  \<close>
  show ?thesis ..
qed

fun dbl :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a" where (structure "G" :: "'a grp") "dbl G x = x \<otimes> x"
fun dbm :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a" where (structure "G" :: "'a grp") "dbm G x = mult x x"

text \<open>inductive with a bracket (4.4, 4.8): on a parameter of the command, and on a variable that
  each rule closes\<close>

inductive gen :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> bool" for G and A where (structure "G" :: "'a grp")
  base: "gen G A x" if "grp G" "x \<in> A"
| step: "gen G A (x \<otimes> y)" if "grp G" "gen G A x" "gen G A y"

inductive gen2 :: "'a set \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" where (structure "G" :: "'a grp")
  base: "gen2 A G x" if "grp G" "x \<in> A"
| step: "gen2 A G (x \<otimes> y)" if "grp G" "gen2 A G x" "gen2 A G y"

lemma short_form: "(x::'a) \<otimes> y = x \<otimes> y" if "grp G \<lbrakk>structure\<rbrakk>" for G :: "'a grp"
  by (rule refl)

ML \<open>
val ctxt = \<^context>;
fun same_rule thm s = Thm.prop_of thm aconv Logic.varify_global (Syntax.read_prop ctxt s);
val _ = check "fun with a bracket: the bracket's variable is that of each equation"
  (same_rule (hd @{thms dbl.simps}) "dbl G x = mon.mult (grp.mon G) (x::'a) x");
val _ = check "fun with a bracket: a name the bracket's structure reads leaves no variable (2.4)"
  (same_rule (hd @{thms dbm.simps}) "dbm G x = mon.mult (grp.mon G) (x::'a) x");
val _ = check "inductive with a bracket on a parameter of the command"
  (same_rule @{thm gen.step}
    "grp G \<Longrightarrow> gen G A x \<Longrightarrow> gen G A y \<Longrightarrow> gen G A (mon.mult (grp.mon G) (x::'a) y)");
val _ = check "inductive with a bracket on a variable that each rule closes"
  (same_rule @{thm gen2.step}
    "grp G \<Longrightarrow> gen2 A G x \<Longrightarrow> gen2 A G y \<Longrightarrow> gen2 A G (mon.mult (grp.mon G) (x::'a) y)");
val _ = check "the short form: a mark in the if part governs the conclusion"
  (same_rule @{thm short_form}
    "grp (G::'a grp) \<Longrightarrow> mon.mult (grp.mon G) (x::'a) y = mon.mult (grp.mon G) x y");
val _ = check "R3: an earlier mark reads the structure term of a later one"
  (reads_prop ctxt "grp (G::'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp twin \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "grp G \<Longrightarrow> grp (grp.twin G) \<Longrightarrow> mon.mult (grp.mon G) (x::'a) y = z");
val _ = check "an annotation in the structure term of a mark is read there"
  (reads_prop ctxt "grp (F ((x::'a) \<otimes> y \<lbrakk>structure: grp (H::'a grp)\<rbrakk>)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"
    "grp (F (mon.mult (grp.mon H) (x::'a) y)) \<Longrightarrow> True");
val thy = \<^theory>;
fun error_of text = run thy text;
val _ = check "R3: a name that only a mark written after it provides"
  (error_of "lemma \"grp twin \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\" by simp" =
    SOME ("The name \"twin\" cannot be resolved inside \"grp twin\"\n" ^
      "Please write its structure: \"twin\<^bsub>G\<^esub>\"; or if \"twin\" is meant as a variable, please fix it first\n" ^
      "At command \"lemma\""));
(*R3 counts a later mark whose scope holds the place, also where a binder of a closing command or
  of the user binds its structure*)
fun r3_twin command =
  SOME ("The name \"twin\" cannot be resolved inside \"grp twin\"\n" ^
    "Please write its structure: \"twin\<^bsub>G\<^esub>\"; or if \"twin\" is meant as a variable, please fix it first\n" ^
    "At command " ^ quote command);
val _ = check "R3 in a clause that inductive closes"
  (error_of "inductive r3i :: \"'a grp \<Rightarrow> bool\" where \"grp twin \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> r3i G\"" =
    r3_twin "inductive");
val _ = check "R3 under a binder the user writes around both marks"
  (error_of "lemma \"\<And>G. grp twin \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\" by simp" =
    r3_twin "lemma");
(*no later mark whose scope holds the place provides the name: Isabelle's reading (2.4)*)
fun twin_free s = member (op =) (Term.add_free_names (Syntax.read_prop ctxt s) []) "twin";
val _ = check "no later mark: the name a variable"
  (twin_free "grp twin \<lbrakk>structure\<rbrakk> \<Longrightarrow> True");
val _ = check "a later mark under a binder that does not hold the place: the name a variable"
  (twin_free "grp twin \<lbrakk>structure\<rbrakk> \<Longrightarrow> (\<And>G. grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> True)");
val _ = check "a later annotation: the name a variable"
  (twin_free "grp twin \<lbrakk>structure\<rbrakk> \<Longrightarrow> P ((x::'a) \<lbrakk>structure: grp (G::'a grp)\<rbrakk>)");
val _ = check "R3: a symbol"
  (error_of "lemma \"grp (F (x \<otimes> y)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\" by simp" =
    SOME ("Notation \"\<otimes>\" cannot be resolved inside \"grp (F (x \<otimes> y))\"\n" ^
      "Please write its structure: \"\<otimes>\<^bsub>G\<^esub>\"\n" ^
      "At command \"lemma\""));
val nested = error_of "lemma \"grp (F (grp H \<lbrakk>structure\<rbrakk>)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\" by simp";
val _ =
  if nested =
    SOME ("\"grp H \<lbrakk>structure\<rbrakk>\" cannot be written inside \"grp (F (grp H \<lbrakk>structure\<rbrakk>))\"\n" ^
      "Please write it before \"grp (F (grp H \<lbrakk>structure\<rbrakk>))\", or annotate the term it is meant for with \"\<lbrakk>structure: grp H\<rbrakk>\"\n" ^
      "At command \"lemma\"")
  then () else error ("Marks_Test: failed: a nested mark: " ^ the_default "(none)" nested);
\<close>

section \<open>Step 5: refusal, and the variables of marks in \<open>context \<dots> begin\<close>\<close>

ML \<open>
val ctxt = \<^context>;
fun in_command name f = Position.setmp_thread_data (Position.label ("command." ^ name) Position.none) f ();
val refusing = Proof_Context.refuse_marks ctxt;
val _ = check "a mark for the whole statement where marks are refused"
  (message (fn () => in_command "locale" (fn () => Syntax.read_prop refusing "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> True")) =
    "Marking \"G\" as an implicit structure is not allowed in \"locale\"");
val _ = check "a mark under a binder is not refused"
  (in_command "locale" (fn () =>
    reads_prop refusing "\<forall>M::'a grp. grp M \<lbrakk>structure\<rbrakk> \<longrightarrow> (x::'a) \<otimes> y = z"
      "\<forall>M::'a grp. grp M \<longrightarrow> mon.mult (grp.mon M) (x::'a) y = z"));
val _ = check "nor an annotation"
  (in_command "locale" (fn () =>
    reads refusing "f ((x::'a) \<otimes> y \<lbrakk>structure: grp (H::'a grp)\<rbrakk>)" "f (mon.mult (grp.mon H) (x::'a) y)"));
val thy = \<^theory>;
fun error_of text = run thy text;
(*a check that shows what it got*)
fun check_text name actual expected =
  if actual = expected then ()
  else error ("Marks_Test: failed: " ^ name ^ ": " ^ the_default "(none)" actual);
val _ = check "a real locale"
  (error_of "locale L = fixes G :: \"'a grp\" assumes \"grp G\" (structure)" =
    SOME "Marking \"G\" as an implicit structure is not allowed in \"locale\"\nAt command \"locale\"");
val _ = check "context: a structure that is an unfixed variable"
  (error_of "context assumes \"grp G \<lbrakk>structure\<rbrakk>\" begin end" =
    SOME "The structure \"G\" is an unfixed variable, which is not allowed\nAt command \"context\"");
val _ = check_text "context: a structure with an unfixed variable"
  (error_of "context assumes \"grp (THE x. x = G) \<lbrakk>structure\<rbrakk>\" begin end")
  (SOME ("The structure \"THE x. x = G\" contains an unfixed variable \"G\", which is not allowed\n" ^
    "At command \"context\""));
val _ = check_text "context: a structure with unfixed variables"
  (error_of "context assumes \"grp (if G = H then G else H) \<lbrakk>structure\<rbrakk>\" begin end")
  (SOME ("The structure \"if G = H then G else H\" contains unfixed variables \"G\" and \"H\", which is not allowed\n" ^
    "At command \"context\""));
val _ = check "context: the variables fixed"
  (is_none (error_of "context fixes G :: \"'a grp\" assumes \"grp G \<lbrakk>structure\<rbrakk>\" begin end"));
val _ = check "context: a structure clause on a fixed variable"
  (is_none (error_of "context fixes G structure \"G\" :: \"_ grp\" begin end"));
\<close>

text \<open>(structure) on a variable of a concept type that no command takes as a mark (4.6, 12.4):
  where the reading refuses marks, the command's name; elsewhere the sentence without a keyword.
  Only an annotation with a position is refused, so these texts run from line 1; two rows put
  (structure) on line 2, as the message points at it, not at the command.\<close>

locale grp_loc = fixes G :: "'a grp"

ML \<open>
val thy = \<^theory>;
fun check_run name text expected = check_text name (run_from Position.start thy text) expected;
fun marked x command =
  SOME ("Marking " ^ quote x ^ " (line 1) as an implicit structure is not allowed in " ^
    quote command ^ "\nAt command " ^ quote command ^ " (line 1)");
fun unsupported x command =
  SOME ("Marking " ^ quote x ^ " (line 1) as an implicit structure is unsupported here\nAt command " ^
    quote command ^ " (line 1)");

val _ = check_run "locale: fixes"
  "locale L = fixes G :: \"'a grp\" (structure)" (marked "G" "locale");
val _ = check_run "experiment: fixes"
  "experiment fixes G :: \"'a grp\" (structure) begin end" (marked "G" "experiment");
val _ = check_run "class: fixes"
  "class cl = fixes G :: \"'a grp\" (structure)" (marked "G" "class");
val _ = check_run "locale: the for of its expression"
  "locale L = grp_loc H for H :: \"'a grp\" (structure)" (marked "H" "locale");
val _ = check_run "interpretation: for"
  "interpretation grp_loc H for H :: \"'a grp\" (structure) ." (marked "H" "interpretation");
val _ = check_run "global_interpretation: for"
  "global_interpretation grp_loc H for H :: \"'a grp\" (structure) ." (marked "H" "global_interpretation");
val _ = check_run "sublocale: for"
  "sublocale grp_loc \<subseteq> grp_loc H for H :: \"'a grp\" (structure) ." (marked "H" "sublocale");
val _ = check_run "interpret: for"
  "notepad begin interpret grp_loc H for H :: \"'a grp\" (structure) . end" (marked "H" "interpret");
val _ = check_run "a bracket that no command takes: Pure's line for each mark"
  ("axiomatization ax_f :: \"'a grp \<Rightarrow> bool\" where " ^
    "(structure \"G\" :: \"'a grp\" and \"H\" :: \"'a grp\") ax_f: \"ax_f G\"")
  (SOME ("Marking \"G\" (line 1) as an implicit structure is not allowed in \"axiomatization\"\n" ^
    "Marking \"H\" (line 1) as an implicit structure is not allowed in \"axiomatization\"\n" ^
    "At command \"<malformed>\" (line 1)"));

val _ = check_run "a variable of obtains"
  "lemma obtains H :: \"'a grp\" (structure) where \"True\" by (rule that) simp" (unsupported "H" "lemma");
val _ = check_run "a variable of consider"
  "notepad begin consider H :: \"'a grp\" (structure) where \"True\" by (rule that) simp end"
  (unsupported "H" "consider");
val _ = check_run "have: for"
  "notepad begin have \"True\" for G :: \"'a grp\" (structure) by simp end" (unsupported "G" "have");
val _ = check_run "assume: for"
  "notepad begin assume \"True\" for G :: \"'a grp\" (structure) end" (unsupported "G" "assume");
val _ = check_run "obtain: for"
  "notepad begin obtain H :: \"'a grp\" where \"True\" for G :: \"'a grp\" (structure) by (rule that) simp end"
  (unsupported "G" "obtain");
val _ = check_run "fun: the for of an equation"
  "fun fs :: \"'a grp \<Rightarrow> nat\" where \"fs G = 0\" for G :: \"'a grp\" (structure)" (unsupported "G" "fun");
val _ = check_run "definition: for"
  "definition dg :: \"'a grp \<Rightarrow> bool\" where \"dg G = True\" for G :: \"'a grp\" (structure)"
  (unsupported "G" "definition");
val _ = check_run "inductive: for"
  "inductive ig :: \"'a grp \<Rightarrow> bool\" for G :: \"'a grp\" (structure) where \"ig G\"" (unsupported "G" "inductive");
val _ = check_run "the head of a definition"
  "definition G :: \"nat grp\" (structure) where \"G = undefined\"" (unsupported "G" "definition");
(*inside an attribute no command is read: the label is the attribute's*)
val _ = check_run "the for of where in a note of a locale"
  "locale L = fixes x :: 'a notes foo = refl[where t = x for G :: \"'a grp\" (structure)]"
  (unsupported "G" "locale");
local
  val note = "fixes G :: \"'a grp\" and x :: 'a " ^
    "notes foo = refl[where t = \"grp G \<lbrakk>structure\<rbrakk> \<and> x \<otimes> x = x\"]";
in
  val _ = check_run "locale: a mark in the term of where" ("locale L = " ^ note) NONE;
  val _ = check_run "experiment: a mark in the term of where"
    ("experiment " ^ note ^ " begin end") NONE;
  val _ = check_text "the mark does not reach the next attribute"
    (run_from (Position.put_id "0" Position.start) thy
      ("locale L = " ^ note ^ "\nnotes bar = refl[where t = \"x \<otimes> x\"]"))
    (SOME (cat_lines
      ["Notation \"\<otimes>\" (line 2) cannot be resolved: no implicit structure here provides it",
       "Please write \"\<otimes>\<^bsub>the structure\<^esub>\" to say which structure is meant",
       "At command \"locale\" (line 1)"]));
end;
(*notation on a fixed variable; in a proof its name is quoted as written, not as fixed*)
val _ = check_run "notation"
  "context grp_loc begin notation G (structure) end" (unsupported "G" "notation");
val _ = check_run "write"
  "notepad begin fix G :: \"'a grp\" write G (structure) end" (unsupported "G" "write");

val _ = check_run "locale: (structure) on line 2"
  "locale L = fixes G :: \"'a grp\"\n (structure)"
  (SOME "Marking \"G\" (line 2) as an implicit structure is not allowed in \"locale\"\nAt command \"locale\" (line 1)");
val _ = check_run "have: (structure) on line 2"
  "notepad begin have \"True\" for G :: \"'a grp\"\n (structure) by simp end"
  (SOME "Marking \"G\" (line 2) as an implicit structure is unsupported here\nAt command \"have\" (line 1)");

val _ = check "without a position: Isabelle's structure"
  (message (fn () =>
    Proof_Context.read_var (\<^binding>\<open>H\<close>, SOME "'a grp", Structure Position.no_range) \<^context>) =
    "(none)");
val _ = check_run "taken as a mark: the for of a short lemma"
  "lemma \"True\" for G :: \"'a grp\" (structure) by simp" NONE;
val _ = check_run "taken as a mark: obtain"
  "notepad begin obtain G :: \"'a grp\" (structure) where \"True\" by (rule that) simp end" NONE;
val _ = check_run "taken as a mark: define"
  "notepad begin define G :: \"'a grp\" (structure) where \"G = undefined\" end" NONE;
\<close>

section \<open>Step 6: a name defined where a mark is in effect (marks plan 4.1, level 6)\<close>

context grp
begin
definition gi :: "'a \<Rightarrow> 'a" where "gi x = inv x"
definition gk :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" where "gk x y = inv x"
(*the constants a bare name reads as by the structures here (Proof_Context.short_name_consts,
  for the field names of a record): an unqualified name key only*)
ML \<open>
val _ = check "short_name_consts in the block"
  (Proof_Context.short_name_consts \<^context> "gi" = ["Marks_Test.grp.gi"]);
val _ = check "short_name_consts: a qualified name, a name that is no key"
  (null (Proof_Context.short_name_consts \<^context> "grp.gi") andalso
    null (Proof_Context.short_name_consts \<^context> "gx"));
val _ = check "short_name_consts in the block, a bracket on a variable: one constant"
  (Proof_Context.short_name_consts
    (Proof_Context.read_bracket [("G", SOME "'a grp")] \<^context>) "gi" = ["Marks_Test.grp.gi"]);
\<close>
end

ML \<open>
val _ = check "short_name_consts without a structure"
  (null (Proof_Context.short_name_consts \<^context> "gi"));
val _ = check "short_name_consts by a bracket on a variable"
  (Proof_Context.short_name_consts
    (Proof_Context.read_bracket [("G", SOME "'a grp")] \<^context>) "gi" = ["Marks_Test.grp.gi"]);
\<close>

context fixes G :: "'a grp" (structure)
begin
definition gi :: "'a \<Rightarrow> 'a" where "gi x = x"
definition gk :: "nat \<Rightarrow> nat" where "gk n = n"
ML \<open>
val _ = check "a name defined in the scope of a mark comes before the mark"
  (reads \<^context> "gi (x::'a)" "Marks_Test.gi (x::'a)");
val _ = check "the mark's entry with its structure written"
  (reads \<^context> "gi\<^bsub>G\<^esub> (x::'a)" "grp.gi G (x::'a)");
(*printing takes the same order: the concept mechanism does not take the name over here.  The
  printer still prints the long "local.gi x", stock's choice: the short name is not unique among
  the constants (names_unique), and the hook is not asked*)
val _ = check "the hook lets the name print" (Proof_Context.printable_const \<^context> "gi");
val _ = check "short_name_consts: none where Isabelle's reading comes first"
  (null (Proof_Context.short_name_consts \<^context> "gi"));
\<close>
context fixes gi :: nat
begin
ML \<open>
val _ = check "short_name_consts: none where Isabelle's reading comes first, a variable fixed"
  (null (Proof_Context.short_name_consts \<^context> "gi"));
\<close>
end
ML \<open>
val _ = prints \<^context> "local.gi x" (Syntax.read_term \<^context> "Marks_Test.gi (x::'a)");
val _ = check "no alias warning where Isabelle's reading comes first"
  (is_none (Concept_Notation.alias_warning_text \<^context>
    {kind = Markup.constantN, binding = Binding.name "gi", name = "Marks_Test.gi"}));
(*the mark's entry stays a candidate behind Isabelle's reading: the type decides, or reading
  asks for one*)
val _ = check "the hook lets gk print" (Proof_Context.printable_const \<^context> "gk");
(*here the printer prints the short name: it is unique, so the hook is asked and lets it through;
  it reads back as the constant*)
val _ = prints \<^context> "gk n" (Syntax.read_term \<^context> "Marks_Test.gk (n::nat)");
val _ = check "the short name reads back as the constant where the type decides"
  (reads \<^context> "gk (n::nat)" "Marks_Test.gk (n::nat)");
val _ = check "the mark's entry where only it fits"
  (reads \<^context> "gk (x::'a) y" "grp.gk G (x::'a) y");
val _ =
  let val msg = (Syntax.read_term \<^context> "gk z"; "(read)") handle ERROR msg => msg
  in check ("the type does not decide: " ^ msg) (String.isPrefix "Ambiguous name \"gk\"" msg) end;
\<close>
end

lemma fixes H :: "'a grp" (structure) shows True
proof -
  ML_val \<open>
    val _ = check "a name defined before the mark took effect comes after it"
      (reads \<^context> "gi (x::'a)" "grp.gi H (x::'a)");
    val _ = check "the mark takes the name over: the hook refuses it"
      (not (Proof_Context.printable_const \<^context> "gi"));
    val _ = check "short_name_consts where the mark takes the name over"
      (Proof_Context.short_name_consts \<^context> "gi" = ["Marks_Test.grp.gi"]);
    val _ = prints \<^context> "Marks_Test.gi x" (Syntax.read_term \<^context> "Marks_Test.gi (x::'a)");
  \<close>
  show ?thesis ..
qed

text \<open>short_name_consts from a parse translation, as record syntax asks it: the structures of the
  statement read so far count\<close>

syntax "_snc" :: "id \<Rightarrow> 'a"  (\<open>SNC'(_')\<close>)
parse_translation \<open>
  [(\<^syntax_const>\<open>_snc\<close>, fn ctxt => fn [t] =>
    (case Term_Position.strip_positions t of
      Free (x, _) => Const (hd (Proof_Context.short_name_consts ctxt x), dummyT)
    | _ => raise TERM ("_snc", [t])))]
\<close>

lemma fixes H :: "'a grp" (structure) shows "SNC(gi) H = grp.gi H"
  by (rule refl)

lemma assumes "grp H" (structure) shows "SNC(gi) H = grp.gi H"
  by (rule refl)

context fixes H :: "'a grp" (structure) and gi :: nat
begin
ML \<open>
val _ = check "short_name_consts: a fixed variable of the name aside"
  (Proof_Context.short_name_consts \<^context> "gi" = ["Marks_Test.grp.gi"]);
\<close>
end

context fixes H :: "'a grp" (structure)
begin
ML \<open>
val _ = check "the alias warning where the mark comes first"
  (is_some (Concept_Notation.alias_warning_text \<^context>
    {kind = Markup.constantN, binding = Binding.name "gi", name = "Marks_Test.gi"}));
\<close>
end

section \<open>Step 7: printing\<close>

concept 'a smon = smult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv3: "True"

context smon begin
notation smult (infixl \<open>*\<close> 70)
end

text \<open>A borrowed symbol in a clause without a mark is Isabelle's, whatever another clause marks (4.8).\<close>

inductive rsb :: "nat smon \<Rightarrow> nat \<Rightarrow> bool" for G where
  a: "rsb G (x * y)" if "smon G" (structure) | b: "rsb G (x * y)"

ML \<open>
val _ =
  let fun same_rule thm s = Thm.prop_of thm aconv Logic.varify_global (Syntax.read_prop \<^context> s) in
    check "a borrowed symbol in the clause with the mark"
      (same_rule @{thm rsb.a} "smon G \<Longrightarrow> rsb G (smon.smult G x y)");
    check "and in the other" (same_rule @{thm rsb.b} "rsb G (times x y)")
  end;
(*the type that one clause gives a structure term decides nothing in another*)
val _ = ["", "for n"] |> List.app (fn fixing =>
  let
    val msg = the_default "(none)" (run \<^theory>
      ("consts psmon :: \"nat \<Rightarrow> 'a smon\" " ^
        "inductive rsc :: \"nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool\" " ^ fixing ^ " where " ^
        "\"rsc n (x * y) c\" if \"smon (psmon n)\" (structure) | \"rsc n m (x * y)\" if \"smon (psmon n)\" (structure)"));
  in
    check ("ambiguous in its clause, whatever is fixed: " ^ msg)
      (String.isPrefix "Ambiguous notation \"*\"" msg)
  end);
\<close>

ML \<open>
(*R3 by the scope as read: the later mark on H carrier reads carrier through the mark on G, so its
  scope is the body of \<And>G, which does not hold the earlier mark (2.4, 5.5)*)
val _ = check "a later mark that reads through a binder's mark: the name a variable"
  (member (op =)
    (Term.add_free_names (Syntax.read_prop \<^context>
      ("smon (F twin) \<lbrakk>structure\<rbrakk> \<Longrightarrow> " ^
        "(\<And>G. grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp (H carrier) \<lbrakk>structure\<rbrakk> \<Longrightarrow> P G)")) [])
    "twin");
\<close>

ML \<open>
val ctxt = \<^context>;
val _ = prints ctxt "m * n" (Syntax.read_term ctxt "Groups.times (m::nat) n");
val _ =
  let val ctxt' = Proof_Context.read_bracket [("G", SOME "nat smon")] ctxt
  in
    prints ctxt' "m *\<^sub>\<emptyset> n" (Syntax.read_term ctxt "Groups.times (m::nat) n")
  end;
\<close>

text \<open>A constant whose short name the concept mechanism takes over prints with a longer name (6.4 "打印" step 4,
  the hook Proof_Context.Printable_Const).\<close>

ML \<open>
val inv_f = Syntax.read_term ctxt "Hilbert_Choice.inv (f::'b \<Rightarrow> 'b)";
val _ = prints ctxt "inv f" inv_f;
val _ =
  let val ctxt' = Proof_Context.read_bracket [("P", SOME "('b \<Rightarrow> 'b) grp")] ctxt
  in prints ctxt' "Hilbert_Choice.inv f" inv_f end;
val _ =
  let val ctxt' = Proof_Context.read_bracket [("P", SOME "('b \<Rightarrow> 'b) smon")] ctxt
  in prints ctxt' "inv f" inv_f end;
\<close>

text \<open>The type written for a bracket's structure is taken off it, checked, and is the type of
  the structure only where its type is not otherwise known (R6.1, R6.2): written with a major
  parent's type on a variable of the child's type, the source is of known type and its view is
  put in; written with a refinement's type, an abbreviation, the abbreviation is expanded.\<close>

ML \<open>
val ([_, _], fixed) =
  Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn),
    (\<^binding>\<open>M\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn)] ctxt;
val under_mon = Proof_Context.read_bracket [("G", SOME "_ mon")] fixed;
val _ = check "a bracket with a major parent's type: G's own type, with the view"
  (reads under_mon "(x::'a) \<otimes> y" "mon.mult (grp.mon G) (x::'a) y");
val _ = prints under_mon "x \<otimes> y" (Syntax.read_term fixed "mon.mult (grp.mon G) (x::'a) y");
val under_cgrp = Proof_Context.read_bracket [("M", SOME "'a cgrp")] fixed;
val _ = check "a bracket with a refinement's type: the abbreviation expanded"
  (reads under_cgrp "(x::'a) \<odot> y" "cgrp.cm M (x::'a) y");
\<close>

lemma fixes G :: "('b \<Rightarrow> 'b) grp" (structure) shows True
proof -
  ML_val \<open>val _ = prints \<^context> "Hilbert_Choice.inv f" inv_f\<close>
  show ?thesis ..
qed

context grp
begin
ML \<open>val _ = prints \<^context> "Hilbert_Choice.inv f" inv_f\<close>
end

lemma fixes G H :: "'a grp" assumes "grp G" (structure) and "grp H" (structure) shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = prints ctxt "x \<otimes> y" (Syntax.read_term ctxt "mon.mult (grp.mon G) (x::'a) y");
    val _ = prints ctxt "x \<otimes>\<^bsub>H\<^esub> y" (Syntax.read_term ctxt "mon.mult (grp.mon H) (x::'a) y");
  \<close>
  show ?thesis ..
qed

context grp
begin
ML \<open>
val msg = message (fn () =>
  Syntax.read_prop \<^context> "grp (H::'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes>\<^bsub>\<S>\<^esub> y = (0::nat)");
val _ =
  if String.isSubstring "x \<otimes>\<^bsub>\<S>\<^esub> y" msg andalso not (String.isSubstring "x \<otimes> y" msg) then ()
  else error ("Marks_Test: failed: a message of the check prints with the statement's marks: " ^ msg);
\<close>
end

section \<open>Step 8: the bracket in the proof that its command opens (Proof_Context.merge_bracket)\<close>

ML \<open>
(*the terms of the outer marks of the slot, and the bracket*)
fun outer_terms ctxt = map #term (#outer (Proof_Context.marks_of ctxt));
fun no_bracket ctxt = null (Proof_Context.bracket_of ctxt);
fun mult_of K = "mon.mult (grp.mon (" ^ K ^ " :: 'a grp)) (x::'a) y";
\<close>

context fixes K :: "'a grp"
begin
notepad (structure "K" :: "'a grp")
begin
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "the bracket leaves when the proof begins" (no_bracket ctxt);
    val _ = check "its mark is an outer mark"
      (case outer_terms ctxt of [Const ("Marks_Test.grp", _) $ Free ("K", _)] => true | _ => false);
    val _ = check "it reads as before" (reads ctxt "(x::'a) \<otimes> y" (mult_of "K"));
    val _ = prints ctxt "x \<otimes> y" (Syntax.read_term ctxt (mult_of "K"));
  \<close>
  fix H :: "'a grp" (structure)
  have A: "(x::'a) \<otimes> y = x \<otimes> y"
  proof -
    ML_val \<open>
      val _ = check "a statement and its own proof read the same: the block's mark before the bracket's"
        (reads \<^context> "(x::'a) \<otimes> y" (mult_of "H"));
    \<close>
    show ?thesis by (rule refl)
  qed
  ML_val \<open>
    val _ = check "the statement read the block's mark"
      (Thm.prop_of @{thm A} aconv
        Syntax.read_prop \<^context> ("HOL.eq (" ^ mult_of "H" ^ ") (" ^ mult_of "H" ^ ")"));
  \<close>
next
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "after next the bracket does not come back" (no_bracket ctxt);
    val _ = check "and its mark is still outer" (reads ctxt "(x::'a) \<otimes> y" (mult_of "K"));
  \<close>
end
end

context fixes K :: "'a grp" and L :: "'a cgrp"
begin
notepad (structure "L" :: "'a cgrp" and "K" :: "'a grp")
begin
  ML_val \<open>
    val _ = check "a bracket of two marks: both go over, in writing order"
      (case outer_terms \<^context> of
        [Const ("Marks_Test.cgrp", _) $ Free ("L", _), Const ("Marks_Test.grp", _) $ Free ("K", _)] => true
      | _ => false);
  \<close>
end
end

context fixes L :: "'a cgrp" (structure) and K :: "'a grp"
begin
notepad (structure "K" :: "'a grp")
begin
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "the bracket's mark goes in front of the outer marks already there"
      (case outer_terms ctxt of
        [Const ("Marks_Test.grp", _) $ Free ("K", _), Const ("Marks_Test.cgrp", _) $ Free ("L", _)] => true
      | _ => false);
    val _ = check "and comes first" (reads ctxt "(x::'a) \<otimes> y" (mult_of "K"));
  \<close>
end

end

text \<open>concept_instance cannot be used inside an unnamed context, so its proof has no older outer
  marks: the bracket, then the marks of its declaration.\<close>

concept_instance s8: mon
  where (structure "G1" :: "'a mon") carrier = H (transparent)  mult = mult (transparent)
  for G1 :: "'a mon" and G2 :: "'a mon" (structure) and H :: "'a set"
  ML_val \<open>
    val _ = check "concept_instance: the bracket, then the marks of its declaration"
      (case outer_terms \<^context> of
        [Const ("Marks_Test.mon", _) $ Free ("G1", _), Const ("Marks_Test.mon", _) $ Free ("G2", _)] => true
      | ts => error ("Marks_Test: failed: concept_instance's order: " ^
          commas (map (Syntax.string_of_term \<^context>) ts)));
  \<close>
  done

ML \<open>
val _ =
  (case run \<^theory> "context fixes K :: nat begin notepad (structure \"K\" :: \"'a grp\") begin end end" of
    SOME msg =>
      check ("a bracket checked first where the proof begins: its error is at the command: " ^ msg)
        (String.isSubstring "At command \"notepad\"" msg)
  | NONE => error "Marks_Test: failed: a bracket wrong only where the proof begins gave no error");
\<close>

ML \<open>
val _ = check "notepad: a bracket on a variable that its proof does not fix is refused"
  (run \<^theory> "notepad (structure \"G\" :: \"'a grp\") begin end" =
    SOME ("The structure \"G\" is an unfixed variable, which is not allowed\nAt command \"notepad\""));
\<close>

text \<open>the closure of a clause is a run of its own (4.3): the mark under a binder written at the
  head of the clause is inner, as in the same text as a lemma; marks on the variables of the
  closure in the order written\<close>

inductive rh :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" where
  "\<And>H. grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> rh G H (x \<otimes> y)"
inductive rg :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" where
  "grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> rg G H (x \<otimes> y)"

ML \<open>
val ctxt = \<^context>;
fun same_rule thm s = Thm.prop_of thm aconv Logic.varify_global (Syntax.read_prop ctxt s);
val _ = check "a binder at the head of a clause is not in the run of the closure"
  (same_rule (hd @{thms rh.intros}) "grp G \<Longrightarrow> grp H \<Longrightarrow> rh G H (mon.mult (grp.mon H) (x::'a) y)");
val _ = check "marks on the variables of the closure in the order written"
  (same_rule (hd @{thms rg.intros}) "grp H \<Longrightarrow> grp G \<Longrightarrow> rg G H (mon.mult (grp.mon H) (x::'a) y)");
\<close>

text \<open>The closure of a clause gives no order (4.3, 4.4, 4.8): a variable that the command or the
  context fixes makes no difference, in the bracket and in the clauses; nor does a mark in another
  clause, before or after.\<close>

inductive ob :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G where (structure "G" :: "'a grp" and "H" :: "'a grp")
  "ob G H (x \<otimes> y)"
inductive ob' :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G where (structure "H" :: "'a grp" and "G" :: "'a grp")
  b1: "ob' G H (x \<otimes> y)" | b2: "ob' G H x \<Longrightarrow> ob' G H (x \<otimes> y)"
inductive oc :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G where
  "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> oc G H (x \<otimes> y)"
inductive oc' :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G where
  "grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> oc' G H (x \<otimes> y)"
inductive od :: "'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G where (structure "G" :: "'a grp")
  "grp (H::'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> od G (x \<otimes> y)"
inductive oe :: "'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G where
  e1: "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> oe G x" | e2: "grp (H::'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> oe G (x \<otimes> y)"
inductive oe' :: "'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G where
  e2: "grp (H::'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> oe' G (x \<otimes> y)" | e1: "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> oe' G x"
inductive of' :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G where (structure "G" :: "'a grp")
  "\<And>H. grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> of' G H (x \<otimes> y)"
context fixes G :: "'a grp" begin
inductive og :: "'a grp \<Rightarrow> 'a \<Rightarrow> bool" where (structure "G" :: "'a grp" and "H" :: "'a grp")
  "og H (x \<otimes> y)"
end

ML \<open>
val ctxt = \<^context>;
fun same_rule thm s = Thm.prop_of thm aconv Logic.varify_global (Syntax.read_prop ctxt s);
val G = "mon.mult (grp.mon G) (x::'a) y" and H = "mon.mult (grp.mon H) (x::'a) y";
val _ = check "a bracket, the first variable fixed by for" (same_rule @{thm ob.intros} ("ob G H (" ^ G ^ ")"));
val _ = check "a bracket, the second variable fixed by for" (same_rule @{thm ob'.b1} ("ob' G H (" ^ H ^ ")"));
val _ = check "the same in the second clause"
  (same_rule @{thm ob'.b2} ("ob' G H x \<Longrightarrow> ob' G H (" ^ H ^ ")"));
val _ = check "marks in a clause, the first variable fixed by for"
  (same_rule @{thm oc.intros} ("grp G \<Longrightarrow> grp H \<Longrightarrow> oc G H (" ^ G ^ ")"));
val _ = check "marks in a clause, the second variable fixed by for"
  (same_rule @{thm oc'.intros} ("grp H \<Longrightarrow> grp G \<Longrightarrow> oc' G H (" ^ H ^ ")"));
val _ = check "a bracket on a fixed variable, a mark on the clause's"
  (same_rule @{thm od.intros} ("grp (H::'a grp) \<Longrightarrow> od G (" ^ G ^ ")"));
val _ = check "a mark on a variable of for in an earlier clause"
  (same_rule @{thm oe.e2} ("grp (H::'a grp) \<Longrightarrow> oe G (" ^ H ^ ")"));
val _ = check "a mark on a variable of for in a later clause"
  (same_rule @{thm oe'.e2} ("grp (H::'a grp) \<Longrightarrow> oe' G (" ^ H ^ ")"));
val _ = check "a binder written in the clause comes first"
  (same_rule @{thm of'.intros} ("grp H \<Longrightarrow> of' G H (" ^ H ^ ")"));
val _ = check "a bracket, the first variable fixed by the context"
  (same_rule @{thm og.intros} ("og G H (" ^ G ^ ")"));
\<close>

text \<open>A mark written in a clause, in its quotes or after a premise of its if, governs that clause
  and no other, whoever fixes the variables of its structure (4.8).\<close>

inductive ra1 :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G and H where
  a: "ra1 G H (x \<otimes> y)" if "grp G" (structure) | b: "ra1 G H (x \<otimes> y)" if "grp H" (structure)
inductive ra2 :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" where
  a: "ra2 G H (x \<otimes> y)" if "grp G" (structure) for G H
| b: "ra2 G H (x \<otimes> y)" if "grp H" (structure) for G H
coinductive ra3 :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" where
  a: "ra3 G H (x \<otimes> y)" if "grp G" (structure) | b: "ra3 G H (x \<otimes> y)" if "grp H" (structure)
inductive ra4 :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G and H where
  a: "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> ra4 G H (x \<otimes> y)" | b: "grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> ra4 G H (x \<otimes> y)"
inductive_set ra5 :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a set" for G and H where
  a: "x \<otimes> y \<in> ra5 G H" if "grp G" (structure) | b: "x \<otimes> y \<in> ra5 G H" if "grp H" (structure)
context fixes G H :: "'a grp" begin
inductive ra6 :: "'a \<Rightarrow> bool" where
  a: "ra6 (x \<otimes> y)" if "grp G" (structure) | b: "ra6 (x \<otimes> y)" if "grp H" (structure)
fun ra7 :: "nat \<Rightarrow> 'a \<Rightarrow> 'a" where
  "ra7 0 x = (if grp G \<lbrakk>structure\<rbrakk> then x \<otimes> x else x)"
| "ra7 (Suc n) x = (if grp H \<lbrakk>structure\<rbrakk> then x \<otimes> x else x)"
function ra10 :: "'a \<Rightarrow> 'a" where "ra10 x = x \<otimes> x" if "grp G" (structure) | "ra10 x = x" if "\<not> grp G"
  ML_val \<open>
    val _ = check "function: a mark after if does not reach the proof"
      (null (outer_terms \<^context>) andalso no_bracket \<^context>);
  \<close>
  by auto
end
text \<open>the bracket comes before the clause's own mark, its variable fixed too\<close>
inductive ra11 :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G and H where (structure "G" :: "'a grp")
  a: "ra11 G H (x \<otimes> y)" | b: "ra11 G H (x \<otimes> y)" if "grp H" (structure)
text \<open>one structure term marked in two clauses has the type that each clause gives it\<close>
consts pgrp :: "nat \<Rightarrow> 'a grp"
inductive ra12 :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool" where
  a: "ra12 n (x \<otimes> y) c" if "grp (pgrp n)" (structure) | b: "ra12 n m (x \<otimes> y)" if "grp (pgrp n)" (structure)
inductive ra13 :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool" for n where
  a: "ra13 n (x \<otimes> y) c" if "grp (pgrp n)" (structure) | b: "ra13 n m (x \<otimes> y)" if "grp (pgrp n)" (structure)
text \<open>so has one in annotations\<close>
inductive ra14 :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool" where
  a: "ra14 n ((x \<otimes> y) \<lbrakk>structure: grp (pgrp n)\<rbrakk>) c" | b: "ra14 n m ((x \<otimes> y) \<lbrakk>structure: grp (pgrp n)\<rbrakk>)"
inductive ra15 :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool" for n where
  a: "ra15 n ((x \<otimes> y) \<lbrakk>structure: grp (pgrp n)\<rbrakk>) c" | b: "ra15 n m ((x \<otimes> y) \<lbrakk>structure: grp (pgrp n)\<rbrakk>)"
text \<open>the structures of both clauses, and one that reads by the mark before it in its clause\<close>
inductive ra8 :: "'a mon \<Rightarrow> ('a set \<Rightarrow> 'a grp) \<Rightarrow> 'a grp \<Rightarrow> bool" for M and mk where
  a: "ra8 M mk twin" if "mon (grp.mon twin)" (structure)
| b: "ra8 M mk (mk carrier)" if "mon M" (structure) and "grp (mk carrier)" (structure)
primrec ra9 :: "nat \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> 'a" where
  "ra9 0 G x = (if grp G \<lbrakk>structure\<rbrakk> then x \<otimes> x else x)"
| "ra9 (Suc n) H x = (if grp H \<lbrakk>structure\<rbrakk> then ra9 n H x \<otimes> x else x)"

ML \<open>
val ctxt = \<^context>;
fun same_rule thm s = Thm.prop_of thm aconv Logic.varify_global (Syntax.read_prop ctxt s);
fun on K = "mon.mult (grp.mon " ^ K ^ ") (x::'a) y";
val _ =
  [("ra1", @{thms ra1.a ra1.b}), ("ra2", @{thms ra2.a ra2.b}), ("ra3", @{thms ra3.a ra3.b}),
    ("ra4", @{thms ra4.a ra4.b})]
  |> List.app (fn (c, [a, b]) =>
    (check ("the mark of the first clause: " ^ c)
      (same_rule a ("grp (G::'a grp) \<Longrightarrow> " ^ c ^ " G H (" ^ on "G" ^ ")"));
     check ("the mark of the second clause: " ^ c)
      (same_rule b ("grp (H::'a grp) \<Longrightarrow> " ^ c ^ " G H (" ^ on "H" ^ ")"))));
val _ = check "inductive_set: the mark of each clause"
  (same_rule @{thm ra5.a} ("grp (G::'a grp) \<Longrightarrow> " ^ on "G" ^ " \<in> ra5 G H") andalso
   same_rule @{thm ra5.b} ("grp (H::'a grp) \<Longrightarrow> " ^ on "H" ^ " \<in> ra5 G H"));
val _ = check "the bracket before the clause's own mark"
  (same_rule @{thm ra11.a} ("ra11 (G::'a grp) H (" ^ on "G" ^ ")") andalso
   same_rule @{thm ra11.b} ("grp (H::'a grp) \<Longrightarrow> ra11 G H (" ^ on "G" ^ ")"));
val _ = [("ra12", @{thm ra12.a}, @{thm ra12.b}), ("ra13", @{thm ra13.a}, @{thm ra13.b})]
  |> List.app (fn (c, a, b) => check ("one structure term at the type of each clause: " ^ c)
    (same_rule a ("grp (pgrp n :: nat grp) \<Longrightarrow> " ^ c ^ " n (mon.mult (grp.mon (pgrp n)) x y) c") andalso
     same_rule b ("grp (pgrp n :: bool grp) \<Longrightarrow> " ^ c ^ " n m (mon.mult (grp.mon (pgrp n)) x y)")));
val _ = [("ra14", @{thm ra14.a}, @{thm ra14.b}), ("ra15", @{thm ra15.a}, @{thm ra15.b})]
  |> List.app (fn (c, a, b) => check ("annotated at the type of each clause: " ^ c)
    (same_rule a (c ^ " n (mon.mult (grp.mon (pgrp n)) x y) c") andalso
     same_rule b (c ^ " n m (mon.mult (grp.mon (pgrp n)) x y)")));
val _ = check "variables that the context fixes"
  (same_rule @{thm ra6.a} ("grp (G::'a grp) \<Longrightarrow> ra6 G H (" ^ on "G" ^ ")") andalso
   same_rule @{thm ra6.b} ("grp (H::'a grp) \<Longrightarrow> ra6 G H (" ^ on "H" ^ ")"));
val _ = check "fun: the mark of each equation"
  (same_rule @{thm ra7.simps(1)} "ra7 G H 0 x = (if grp G then mon.mult (grp.mon G) (x::'a) x else x)" andalso
   same_rule @{thm ra7.simps(2)} "ra7 G H (Suc n) x = (if grp H then mon.mult (grp.mon H) (x::'a) x else x)");
val _ = check "primrec: the mark of each equation"
  (same_rule @{thm ra9.simps(1)} "ra9 0 G x = (if grp G then mon.mult (grp.mon G) (x::'a) x else x)" andalso
   same_rule @{thm ra9.simps(2)}
    "ra9 (Suc n) H x = (if grp H then mon.mult (grp.mon H) (ra9 n H x) (x::'a) else x)");
val _ = check "a name that another clause's mark provides: a variable"
  (same_rule @{thm ra8.a} "mon (grp.mon (twin::'a grp)) \<Longrightarrow> ra8 M mk twin");
val _ = check "a mark read by the mark before it in its clause"
  (same_rule @{thm ra8.b}
    "mon (M::'a mon) \<Longrightarrow> grp (mk (mon.carrier M)) \<Longrightarrow> ra8 M mk (mk (mon.carrier M))");

(*where no mark governs*)
fun error_of text = run \<^theory> text;
val no_structure =
  "Notation \"\<otimes>\" cannot be resolved: no implicit structure here provides it\n" ^
  "Please write \"\<otimes>\<^bsub>the structure\<^esub>\" to say which structure is meant\n";
val marked_clause = "\"rb G x\" if \"grp G\" (structure)" and plain_clause = "\"rb G (x \<otimes> y)\"";
val _ = [(marked_clause, plain_clause), (plain_clause, marked_clause)] |> List.app (fn (c1, c2) =>
  check_text "a clause without a mark"
    (error_of ("inductive rb :: \"'a grp \<Rightarrow> 'a \<Rightarrow> bool\" for G where " ^ c1 ^ " | " ^ c2))
    (SOME (no_structure ^ "At command \"inductive\"")));

(*in the other commands with premises after if*)
val _ = check_text "definition: the whole statement"
  (error_of ("definition rd :: \"'a grp \<Rightarrow> 'a \<Rightarrow> 'a\" where \"rd G x = x \<otimes> x\" if \"grp G\" (structure) " ^
    "ML \<open>if Thm.prop_of @{thm rd_def} aconv Logic.varify_global (Syntax.read_prop \<^context> " ^
    "\"grp G \<Longrightarrow> rd G (x::'a) = mon.mult (grp.mon G) x x\") then () else error \"differs\"\<close>")) NONE;
val _ = check_text "axiomatization: every conclusion"
  (error_of ("axiomatization rx :: \"'a grp \<Rightarrow> 'a \<Rightarrow> bool\" where rx1: \"rx G (x \<otimes> x)\" and rx2: \"rx G (x \<otimes> y)\" " ^
    "if \"grp G\" (structure) for G :: \"'a grp\"")) NONE;

(*where (structure) is no syntax, and a premise that is no concept fact*)
fun syntax_error text =
  (case error_of text of SOME msg => String.isPrefix "Outer syntax error" msg | NONE => false);
val _ = check "after the conclusion of a clause"
  (syntax_error "inductive rb :: \"'a grp \<Rightarrow> bool\" for G where \"rb G\" (structure)");
val _ = check "a pattern after a premise of if"
  (syntax_error "inductive rb :: \"'a grp \<Rightarrow> bool\" for G where \"rb G\" if \"grp G\" (is ?P)");
val _ = check "a pattern after (structure)"
  (syntax_error "inductive rb :: \"'a grp \<Rightarrow> bool\" for G where \"rb G\" if \"grp G\" (structure) (is ?P)");
val _ = check_text "no concept fact after if"
  (error_of "inductive rb :: \"'a set \<Rightarrow> bool\" where \"rb A\" if \"finite A\" (structure)")
  (SOME "The term \"finite A\" marked as an implicit structure must be a concept fact\nAt command \"inductive\"");
\<close>

text \<open>A type written on a clause's own for counts in the clause, as one on the command's for (4.8).\<close>

inductive ft1 where "ft1 x" for x :: nat
inductive ft2 where "ft2 x" if "y = y" for x :: nat and y :: bool
fun ft3 where "ft3 x = x" for x :: nat
primrec ft4 where "ft4 d 0 = d" for d :: bool | "ft4 d (Suc n) = ft4 d n" for d
inductive ft5 where "ft5 x y" for x :: nat | "ft5 x y" for y :: bool
inductive ft6 where "ft6 x y" for x :: 'a and y :: 'a
inductive ft7 for a :: nat where "ft7 a x"
inductive ft8 where "ft8 a x" for a :: nat
fun ft9 :: "'a::order \<Rightarrow> 'a \<Rightarrow> bool" where "ft9 x y = (x \<le> y)" for x y :: 'a
inductive ft10 :: "nat \<Rightarrow> bool" where "ft10 (x * y)" if "smon G" (structure) for G :: "nat smon"
context fixes G :: "nat smon" begin
inductive ft11 :: "nat \<Rightarrow> bool" where "ft11 (x * y)" if "smon G" (structure)
end

ML \<open>
fun same_type (c, T) =
  let val U = Sign.the_const_type \<^theory> c in
    check (c ^ " :: " ^ Syntax.string_of_typ \<^context> U) (Type.raw_equiv (U, Logic.varifyT_global T))
  end;
val _ =
  [(\<^const_name>\<open>ft1\<close>, \<^typ>\<open>nat \<Rightarrow> bool\<close>),
   (\<^const_name>\<open>ft2\<close>, \<^typ>\<open>nat \<Rightarrow> bool\<close>),
   (\<^const_name>\<open>ft3\<close>, \<^typ>\<open>nat \<Rightarrow> nat\<close>),
   (\<^const_name>\<open>ft4\<close>, \<^typ>\<open>bool \<Rightarrow> nat \<Rightarrow> bool\<close>),
   (\<^const_name>\<open>ft5\<close>, \<^typ>\<open>nat \<Rightarrow> bool \<Rightarrow> bool\<close>),
   (\<^const_name>\<open>ft6\<close>, \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> bool\<close>),
   (\<^const_name>\<open>ft7\<close>, \<^typ>\<open>nat \<Rightarrow> 'a \<Rightarrow> bool\<close>),
   (\<^const_name>\<open>ft8\<close>, \<^typ>\<open>nat \<Rightarrow> 'a \<Rightarrow> bool\<close>)] |> List.app same_type;
val ctxt = \<^context>;
fun same_rule thm s = Thm.prop_of thm aconv Logic.varify_global (Syntax.read_prop ctxt s);
val _ = check "a variable of a premise only" (same_rule @{thm ft2.intros} "(y::bool) = y \<Longrightarrow> ft2 x");
val _ = check "the structure at the type on the clause's own for"
  (same_rule @{thm ft10.intros} "smon (G::nat smon) \<Longrightarrow> ft10 (smon.smult G x y)");
val _ = check "as where the context fixes it"
  (same_rule @{thm ft11.intros} "smon (G::nat smon) \<Longrightarrow> ft11 G (smon.smult G x y)");
fun fails_with s text =
  let val msg = the_default "(none)" (run \<^theory> text)
  in check ("refused, " ^ s ^ ": " ^ msg) (String.isSubstring s msg) end;
val _ = fails_with "Clash of types" "inductive bad :: \"bool \<Rightarrow> bool\" where \"bad x\" for x :: nat";
val _ = fails_with "Inconsistent sort constraints for type variable"
  "inductive bad where \"bad x\" if \"(y :: 'a::order) = y\" for x :: 'a";
\<close>

text \<open>Specification.read_multi_specs: the mark in the input of a premise, read alike before and after a
  common parameter moves from the clauses to the command; the context that comes back treats its
  statements as usual.\<close>

ML \<open>
local
  val structure_premise =
    Syntax.add_structure_mark Position.none o Syntax.implode_input o Input.string;
  val G = (Binding.name "G", SOME "'a grp", NoSyn) and H = (Binding.name "H", SOME "'a grp", NoSyn);
  val rc = (Binding.name "rc", SOME "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool", NoSyn);
  fun clause K vars =
    ((Binding.empty_atts, "rc G H (x \<otimes> y)"), [structure_premise ("grp " ^ K)], vars);
  (*without types, the variables that the clause closes free*)
  fun plain t =
    Term.subst_bounds (rev (map Free (Term.strip_qnt_vars "Pure.all" t)), Term.strip_qnt_body "Pure.all" t)
    |> Term.map_types (K dummyT);
  fun read vars specs =
    let val ((_, rules), ctxt') = Specification.read_multi_specs (rc :: vars) specs \<^context>
    in (map (plain o #2) rules, ctxt') end;
in
  val (apart, ctxt1) = read [] [clause "G" [G, H], clause "H" [G, H]];
  val (moved, ctxt2) = read [G, H] [clause "G" [], clause "H" []];
  val expected =
    ["grp G \<Longrightarrow> rc G H (mon.mult (grp.mon G) x y)", "grp H \<Longrightarrow> rc G H (mon.mult (grp.mon H) x y)"]
    |> map (plain o Syntax.read_prop ctxt1);
  val _ = check "the parameters in the clauses" (eq_list (op aconv) (apart, expected));
  val _ = check "the parameters moved to the command" (eq_list (op aconv) (moved, expected));
  val _ = check "the context that comes back"
    (not (exists Proof_Context.statements_separate [ctxt1, ctxt2]));
end;
\<close>

text \<open>The structure terms of the marks of one bracket: each uses those written before it there, in every
  clause, whatever is fixed (5.5).\<close>

consts shift :: "'a \<Rightarrow> 'a grp \<Rightarrow> 'a grp"

ML \<open>
fun error_of text = run \<^theory> text;
val uses_later = "(structure \"shift (a \<otimes> a) H\" :: \"'a grp\" and \"G\" :: \"'a grp\")";
val got = ["", "for G", "for G H", "for G and H and a"] |> map (fn fixing =>
  error_of ("inductive pb :: \"'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool\" " ^ fixing ^ " where " ^ uses_later ^
    " \"pb G H a\""));
val got' =
  error_of ("context fixes G :: \"'a grp\" begin inductive pb :: \"'a grp \<Rightarrow> 'a \<Rightarrow> bool\" where " ^
    uses_later ^ " \"pb H a\" end");
val _ = List.app (fn msg =>
  check ("a mark of the bracket that uses a later one: " ^ the_default "(none)" msg)
    (msg = SOME ("Notation \"\<otimes>\" cannot be resolved inside \"grp (shift (a \<otimes> a) H)\"\n" ^
      "Please write its structure: \"\<otimes>\<^bsub>G\<^esub>\"\nAt command \"inductive\""))) (got' :: got);
\<close>

text \<open>a mark written in a clause counts as a later one for the bracket, whatever is fixed and
  whichever clause it is in; one that a written binder limits does not\<close>

ML \<open>
fun with_clauses fixing (c1, c2) =
  the_default "(none)" (error_of ("inductive ph :: \"'a grp \<Rightarrow> 'a \<Rightarrow> bool\" " ^ fixing ^
    " where (structure \"shift (a \<otimes> a) H\" :: \"'a grp\") " ^ c1 ^ " | " ^ c2));
val plain = "\"ph H a\"" and marked = "\"grp (K :: 'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> ph H a\"";
val bound = "\"(\<And>K :: 'a grp. grp K \<lbrakk>structure\<rbrakk> \<Longrightarrow> True) \<Longrightarrow> ph H a\"";
val _ = ["", "for H", "for H and a", "for H and K"] |> List.app (fn fixing =>
  [(plain, marked), (marked, plain)] |> List.app (fn clauses =>
    let val msg = with_clauses fixing clauses in
      check ("a mark in a clause provides the symbol, " ^ quote fixing ^ ": " ^ msg)
        (msg = "Notation \"\<otimes>\" cannot be resolved inside \"grp (shift (a \<otimes> a) H)\"\n" ^
          "Please write its structure: \"\<otimes>\<^bsub>K::'a grp\<^esub>\"\nAt command \"inductive\"")
    end));
val _ = ["", "for H and a"] |> List.app (fn fixing =>
  let val msg = with_clauses fixing (plain, bound) in
    check ("a mark under a written binder does not count: " ^ msg)
      (String.isPrefix "Notation \"\<otimes>\" cannot be resolved" msg andalso not (String.isSubstring "inside" msg))
  end);
\<close>

text \<open>so does a mark in a value of an instance (4.6)\<close>

ML \<open>
val _ =
  let
    val msg = the_default "(none)" (error_of ("concept_instance pv: mon where (structure \"shift (a \<otimes> a) H\" :: \"'a grp\") " ^
      "carrier = \"{x :: 'a. grp K \<lbrakk>structure\<rbrakk>}\" mult = \"\<lambda>x y. x\" for H K :: \"'a grp\" and a by -"));
  in
    check ("a mark in a value of an instance provides the symbol: " ^ msg)
      (String.isPrefix "Notation \"\<otimes>\" cannot be resolved inside \"grp (shift (a \<otimes> a) H)\"" msg)
  end;
\<close>

text \<open>the copies of a mark of the bracket in the other clauses, and in the premises after "if", are no
  later marks for it\<close>

ML \<open>
val _ = ["\"pz G a M\"", "\"pz G a M\" | \"pz G a M\""] |> List.app (fn clauses =>
  let
    val msg = the_default "(none)" (error_of ("inductive pz :: \"'a grp \<Rightarrow> 'a \<Rightarrow> 'a mon \<Rightarrow> bool\" " ^
      "for G and a where (structure \"M\" :: \"'a mon\" and \"shift (a \<odot> a) G\" :: \"'a cgrp\") " ^ clauses));
  in
    check ("a symbol that only the mark itself provides: " ^ msg)
      (String.isPrefix "Notation \"\<odot>\" cannot be resolved: no implicit structure here provides it" msg)
  end);
\<close>

inductive ri :: "'a grp \<Rightarrow> bool" where (structure "twin" :: "'a grp") "ri twin" if "grp twin"
inductive ri' :: "'a grp \<Rightarrow> bool" where (structure "twin" :: "'a grp") "grp twin \<Longrightarrow> ri' twin"

inductive pc :: "'a mon \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  where (structure "M" :: "'a mon" and "shift (a \<otimes> a) G" :: "'a grp") "pc M G a (inv x)"
context fixes G :: "'a grp" and a :: 'a begin
inductive pd :: "'a mon \<Rightarrow> 'a \<Rightarrow> bool"
  where (structure "M" :: "'a mon" and "shift (a \<otimes> a) G" :: "'a grp")
    d1: "pd M (inv x)" | d2: "pd L x \<Longrightarrow> pd M (inv x)"
text \<open>the second mark reads as one on the clause's variable, so it does not enter the proof\<close>
function pe :: "'a mon \<Rightarrow> 'a \<Rightarrow> 'a"
  where (structure "M" :: "'a mon" and "shift (a \<otimes> a) G" :: "'a grp") "pe M x = inv x"
  ML_val \<open>
    val _ = check "a mark that reads a symbol on a clause's variable does not reach the proof"
      (null (outer_terms \<^context>));
  \<close>
  by pat_completeness auto
function pe' :: "'a mon \<Rightarrow> 'a \<Rightarrow> 'a"
  where (structure "M" :: "'a mon" and "shift a G" :: "'a grp") "pe' M x = inv x"
  ML_val \<open>
    val _ = check "a mark on fixed variables after one on a clause's variable reaches the proof"
      (length (outer_terms \<^context>) = 1);
  \<close>
  by pat_completeness auto
end
text \<open>an outer mark provides the symbol: the first mark uses that, not the second\<close>
context fixes K :: "'a grp" assumes K: "grp K" (structure) begin
inductive pf :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G
  where (structure "shift (a \<otimes> a) H" :: "'a grp" and "G" :: "'a grp")
    f1: "pf G H (inv a)" | f2: "pf G H a \<Longrightarrow> pf G H (inv a)"
text \<open>nor does it use a mark written in a clause\<close>
inductive pg :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G
  where (structure "shift (a \<otimes> a) H" :: "'a grp")
    g1: "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> pg G H (inv a)" | g2: "pg G H a \<Longrightarrow> pg G H (inv a)"
end

ML \<open>
val ctxt = \<^context>;
fun same_rule thm s = Thm.prop_of thm aconv Logic.varify_global (Syntax.read_prop ctxt s);
fun inv_on K = "(grp.inv (shift (mon.mult " ^ K ^ " (a::'a) a) G) x)";
val as_ri = Term.map_aterms
  (fn Const (\<^const_name>\<open>ri'\<close>, T) => Const (\<^const_name>\<open>ri\<close>, T) | t => t);
val _ = check ("a premise after if reads as one in the clause: " ^ Syntax.string_of_term ctxt (Thm.prop_of @{thm ri.intros}))
  (Thm.prop_of @{thm ri.intros} aconv as_ri (Thm.prop_of @{thm ri'.intros}));
val _ = check "a mark of the bracket that uses an earlier one, nothing fixed"
  (same_rule @{thm pc.intros} ("pc M G a " ^ inv_on "M"));
val _ = check "the earlier one on a clause's variable, the other on fixed ones"
  (same_rule @{thm pd.d1} ("pd G a M " ^ inv_on "M"));
val _ = check "the same in the second clause" (same_rule @{thm pd.d2} ("pd G a L x \<Longrightarrow> pd G a M " ^ inv_on "M"));
val _ = [("pf.f1", @{thm pf.f1}), ("pf.f2", @{thm pf.f2}), ("pg.g1", @{thm pg.g1}), ("pg.g2", @{thm pg.g2})]
  |> List.app (fn (name, thm) => check ("an outer mark provides the symbol: " ^ name)
    (exists_subterm (fn t => t aconv
        Logic.varify_global (Syntax.read_term ctxt "grp.inv (shift (mon.mult (grp.mon K) (a::'a) a) H) a"))
      (Thm.prop_of thm)));
\<close>

text \<open>messages show the variables of binders and of clauses by name\<close>

ML \<open>
fun error_of text = run \<^theory> text;
val _ = check_text "no concept fact, a bound variable" (error_of "lemma \"\<And>H. finite H \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\" by simp")
  (SOME "The term \"finite H\" marked as an implicit structure must be a concept fact\nAt command \"lemma\"");
val _ = check_text "no concept fact, a variable of a clause"
  (error_of "inductive nb :: \"'a set \<Rightarrow> bool\" where \"finite H \<lbrakk>structure\<rbrakk> \<Longrightarrow> nb H\"")
  (SOME "The term \"finite H\" marked as an implicit structure must be a concept fact\nAt command \"inductive\"");
val _ = check_text "a mark inside another, a variable of a clause"
  (error_of "inductive nb :: \"'a grp \<Rightarrow> bool\" where \"grp (F (grp H \<lbrakk>structure\<rbrakk>)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> nb H\"")
  (SOME ("\"grp H \<lbrakk>structure\<rbrakk>\" cannot be written inside \"grp (F (grp H \<lbrakk>structure\<rbrakk>))\"\n" ^
    "Please write it before \"grp (F (grp H \<lbrakk>structure\<rbrakk>))\", or annotate the term it is meant for with \"\<lbrakk>structure: grp H\<rbrakk>\"\n" ^
    "At command \"inductive\""));
fun check_prefix name actual prefix =
  if String.isPrefix prefix (the_default "" actual) then ()
  else error ("Marks_Test: failed: " ^ name ^ ": " ^ the_default "(none)" actual);
val _ = check_prefix "a name that a bound structure does not provide"
  (error_of "lemma \"\<And>M::'a mon. inv\<^bsub>M\<^esub> x = x\" by simp") "The name \"inv\<^bsub>M\<^esub>\" cannot be resolved";
val _ = check_prefix "a name that a concept written on a bound structure does not provide"
  (error_of "lemma \"\<And>M::'a mon. inv\<^bsub>mon M\<^esub> x = x\" by simp") "The name \"inv\<^bsub>mon M\<^esub>\" cannot be resolved";
\<close>

text \<open>The variables of obtains and of consider are as those of a clause: a mark on them is for its
  case, and stands where it is written (4.3).\<close>

lemma obt: fixes G :: "'a grp" (structure) assumes "grp G"
  obtains H :: "'a grp" where "grp H \<lbrakk>structure\<rbrakk>" and "(x::'a) \<otimes> y = x \<otimes> y"
  by (rule that [OF assms refl])
lemma obt2: fixes G :: "'a grp" assumes "grp G"
  obtains (a) H :: "'a grp" where "grp H \<lbrakk>structure\<rbrakk>" and "(x::'a) \<otimes> y = x \<otimes> y"
    | (b) K :: "'a grp" where "grp K \<lbrakk>structure\<rbrakk>" and "(y::'a) \<otimes> x = y \<otimes> x"
  by (rule a [OF assms refl])

ML \<open>
val ctxt = \<^context>;
fun same_rule thm s = Thm.prop_of thm aconv Logic.varify_global (Syntax.read_prop ctxt s);
fun refl_on K x y =
  let val t = "mon.mult (grp.mon " ^ K ^ ") (" ^ x ^ "::'a) " ^ y in t ^ " = " ^ t end;
val _ = check "obtains: the mark on the variable of fixes first"
  (same_rule @{thm obt} ("grp G \<Longrightarrow> (\<And>H::'a grp. grp H \<Longrightarrow> " ^ refl_on "G" "x" "y" ^ " \<Longrightarrow> thesis) \<Longrightarrow> thesis"));
val _ = check "obtains: each case by its own mark"
  (same_rule @{thm obt2}
    ("grp (G::'a grp) \<Longrightarrow> (\<And>H::'a grp. grp H \<Longrightarrow> " ^ refl_on "H" "x" "y" ^ " \<Longrightarrow> thesis) \<Longrightarrow> " ^
      "(\<And>K::'a grp. grp K \<Longrightarrow> " ^ refl_on "K" "y" "x" ^ " \<Longrightarrow> thesis) \<Longrightarrow> thesis"));
\<close>

notepad
begin
  fix G :: "'a grp" and x y :: 'a
  assume G: "grp G \<lbrakk>structure\<rbrakk>"
  consider H :: "'a grp" where "grp H \<lbrakk>structure\<rbrakk>" and "x \<otimes> y = x \<otimes> y" by (rule that [OF G refl])
  ML_val \<open>
    val _ = check "consider: the mark of the proof block first"
      (exists_subterm (fn t => t aconv Syntax.read_term \<^context> "mon.mult (grp.mon G) x y")
        (Thm.prop_of @{thm this}));
  \<close>
end

function dbl2 :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a" where (structure "G" :: "'a grp") "dbl2 G x = x \<otimes> x"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "function: the variable of each equation does not reach the proof"
      (no_bracket ctxt andalso null (outer_terms ctxt));
  \<close>
  by pat_completeness auto

ML \<open>
(*the sorts of schematic type variables left out: the package's theorem carries its own*)
fun sortless t = Term.map_types (Term.map_atyps (fn TVar (xi, _) => TVar (xi, []) | T => T)) t;
val _ =
  let
    val th = hd @{thms dbl2.psimps};
    val expected =
      Logic.varify_global (Syntax.read_prop \<^context>
        "dbl2_dom (G, x) \<Longrightarrow> dbl2 G x = mon.mult (grp.mon G) (x::'a) x");
  in
    check ("function with a bracket: the equation reads the bracket: " ^
        \<^make_string> (map snd (Term.add_tvars (Thm.prop_of th) [])))
      (sortless (Thm.prop_of th) aconv sortless expected)
  end;
\<close>

section \<open>Structures typed only through a view, ill-typed structures, and copies (notation plan
  11.2 item 11; re-review of batch 2)\<close>

definition msub :: "'a mon \<Rightarrow> 'a set \<Rightarrow> 'a mon" where "msub M A = M"

context fixes G :: "'a grp" and A :: "'a set"
begin
ML \<open>
val ctxt = \<^context>;
(*inference on the structure alone fails; the whole structure is one copy of unknown type, and
  the view goes in afterwards*)
val _ = check "carrier\<^bsub>msub G A\<^esub>: a structure typed only through a view"
  (reads ctxt "carrier\<^bsub>msub G A\<^esub>" "mon.carrier (msub (grp.mon G) A)");
val _ = check "carrier\<^bsub>mon (msub G A)\<^esub>: the same under C K"
  (reads ctxt "carrier\<^bsub>mon (msub G A)\<^esub>" "mon.carrier (msub (grp.mon G) A)");
fun unification_failure s =
  String.isPrefix "Type unification failed" (message (fn () => Syntax.read_term ctxt s));
val _ = check "an ill-typed written structure: Isabelle's type error"
  (unification_failure "inv\<^bsub>msub G (x::'a)\<^esub> y");
val _ = check "an ill-typed structure under C K: Isabelle's type error"
  (unification_failure "inv\<^bsub>grp (msub G (x::'a))\<^esub> y");
\<close>
end

ML \<open>
val ctxt = \<^context>;
(*the written type of the bracket is checked: 'a cgrp is 'a grp*)
val _ = check "a bracket on an undeclared variable with the type of a refinement"
  (reads (Proof_Context.read_bracket [("N", SOME "'a cgrp")] ctxt) "(x::'a) \<odot> y"
    "cgrp.cm (N::'a grp) x y");
val pos_bound = Type.constraint (Type_Infer.param 0 ("'p", [])) (Bound 0);
val _ = check "a copy of a bound variable keeps its position constraint"
  (exists (fn (_, u) => u = pos_bound)
    (#copies (Concept_Notation.read_structure ctxt [dummyT] (TVar (("'a", 0), [])) (Free ("f", dummyT) $ pos_bound))));
(*each placeholder's emission takes all the indices of its candidates' types*)
val _ = check "two occurrences of a name by one undeclared mark"
  (reads_prop ctxt
    "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> inv (a::int) = b \<Longrightarrow> inv (f::nat \<Rightarrow> nat) = g"
    "grp G \<Longrightarrow> grp.inv G (a::int) = b \<Longrightarrow> Hilbert_Choice.inv (f::nat \<Rightarrow> nat) = g");
val _ = check "three occurrences of a name by one undeclared mark"
  (reads_prop ctxt
    "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> inv (a::int) = b \<Longrightarrow> inv (c::int) = d \<Longrightarrow> inv (f::nat \<Rightarrow> nat) = g"
    "grp G \<Longrightarrow> grp.inv G (a::int) = b \<Longrightarrow> grp.inv G (c::int) = d \<Longrightarrow> Hilbert_Choice.inv (f::nat \<Rightarrow> nat) = g");
val _ = check "a mark whose structure is written with a type: its line quotes the type"
  (message (fn () => Syntax.read_prop ctxt
    "grp (G::'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp (H::'b grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<otimes> y = z") =
    cat_lines
     ["Ambiguous notation \"\<otimes>\"",
      "Candidates:",
      "  mon.mult (grp.mon G)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp (G::'a grp)\")",
      "  mon.mult (grp.mon H)  : 'b \<Rightarrow> 'b \<Rightarrow> 'b    (from \"grp (H::'b grp)\")",
      "Please annotate an operand with its type"]);
\<close>

section \<open>The type of a copy of a mark's structure not determined (notation plan 6.6 R6.4, 6.7 E2
  "最后检查", 10.1 "标记的结构里拷贝的类型未定")\<close>

definition app :: "'c \<Rightarrow> ('c \<Rightarrow> 'a grp) \<Rightarrow> 'a grp" where "app z f = f z"

ML \<open>
val ctxt = \<^context>;
fun msg s = message (fn () => Syntax.read_prop ctxt s);
val two_marks = "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> ";
val _ = check "two undeclared marks, an operand typed: ambiguous"
  (msg (two_marks ^ "(x::'a) \<otimes> y = z") = cat_lines
    ["Ambiguous notation \"\<otimes>\"",
     "Candidates:",
     "  mon.mult (grp.mon G)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp G\", if G :: 'a grp)",
     "  mon.mult (grp.mon H)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp H\", if H :: 'a grp)",
     "Please write one of the above terms"]);
val _ = check "H typed: still ambiguous"
  (msg "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp (H::'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z" = cat_lines
    ["Ambiguous notation \"\<otimes>\"",
     "Candidates:",
     "  mon.mult (grp.mon G)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp G\", if G :: 'a grp)",
     "  mon.mult (grp.mon H)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp (H::'a grp)\")",
     "Please write one of the above terms"]);
val _ = check "G typed with the operand's type: G's"
  (reads_prop ctxt "grp (G::'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "grp (G::'a grp) \<Longrightarrow> grp H \<Longrightarrow> mon.mult (grp.mon G) (x::'a) y = z");
val _ = check "G typed with another type: H's"
  (reads_prop ctxt "grp (G::'b grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "grp (G::'b grp) \<Longrightarrow> grp H \<Longrightarrow> mon.mult (grp.mon H) (x::'a) y = z");
val _ = check "G typed, the operands not: B7"
  (msg "grp (G::'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<otimes> y = z" = cat_lines
    ["Ambiguous notation \"\<otimes>\"",
     "Candidates:",
     "  mon.mult (grp.mon G)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a       (from \"grp (G::'a grp)\")",
     "  mon.mult (grp.mon H)  : ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a    (from \"grp H\")",
     "Please annotate an operand with its type"]);
val _ = check "three marks, G of another type: H's and K's"
  (msg "grp (G::'b grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp K \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z" = cat_lines
    ["Ambiguous notation \"\<otimes>\"",
     "Candidates:",
     "  mon.mult (grp.mon H)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp H\", if H :: 'a grp)",
     "  mon.mult (grp.mon K)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp K\", if K :: 'a grp)",
     "Please write one of the above terms"]);
val _ = check "a name, its type written: ambiguous"
  (msg (two_marks ^ "(inv :: 'a \<Rightarrow> 'a) x = y") = cat_lines
    ["Ambiguous name \"inv\"",
     "Candidates:",
     "  grp.inv G  : 'a \<Rightarrow> 'a    (from \"grp G\", if G :: 'a grp)",
     "  grp.inv H  : 'a \<Rightarrow> 'a    (from \"grp H\", if H :: 'a grp)",
     "Please write one of the above terms"]);
(*of the copies z and f, the type of z does not matter to the candidate; the line hides the view
  on app z f, which reading puts back (6.4 G2)*)
val _ = check "the condition is on f"
  (msg "grp (app z f) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = w" = cat_lines
    ["Ambiguous notation \"\<otimes>\"",
     "Candidates:",
     "  mon.mult (app z f)    : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp (app z f)\", if f :: _ \<Rightarrow> 'a grp)",
     "  mon.mult (grp.mon H)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp H\", if H :: 'a grp)",
     "Please write one of the above terms"]);
val _ = check "f annotated: reads"
  (reads_prop ctxt
    "grp (app z (f :: _ \<Rightarrow> 'a grp)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = w"
    "grp (app z (f :: _ \<Rightarrow> 'a grp)) \<Longrightarrow> grp H \<Longrightarrow> mon.mult (grp.mon (app z f)) (x::'a) y = w");
val smon_lines =
  ["Candidates:",
   "  smon.smult S  : ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a           (from \"smon S\")",
   "  times         : ?'a::times \<Rightarrow> ?'a \<Rightarrow> ?'a    (without a structure)"];
val _ = check "one mark, the original symbol, the operands open: B7"
  (msg "smon S \<lbrakk>structure\<rbrakk> \<Longrightarrow> x * y = z" =
    cat_lines (["Ambiguous notation \"*\""] @ smon_lines @ ["Please annotate an operand with its type"]));
val _ = check "the same, an operand typed: reads"
  (reads_prop ctxt "smon S \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) * y = z"
    "smon S \<Longrightarrow> smon.smult S (x::'a) y = z");
val _ = check "the same, the operands of type nat: ambiguous"
  (msg "smon S \<lbrakk>structure\<rbrakk> \<Longrightarrow> (m::nat) * n = k" = cat_lines
    ["Ambiguous notation \"*\"",
     "Candidates:",
     "  smon.smult S  : nat \<Rightarrow> nat \<Rightarrow> nat    (from \"smon S\", if S :: nat smon)",
     "  times         : nat \<Rightarrow> nat \<Rightarrow> nat    (without a structure)",
     "Please write one of the above terms"]);
(*fixed without a type, or with a part of it not written, a variable reads as one not fixed*)
fun fixing T xs = #2 (Proof_Context.add_fixes (map (fn x => (Binding.name x, T, NoSyn)) xs) ctxt);
fun partly c = SOME (Type (Proof_Context.intern_type ctxt c, [dummyT]));
fun msg' ctxt' s = message (fn () => Syntax.read_prop ctxt' s);
val typed_product = two_marks ^ "(x::'a) \<otimes> y = z";
val nat_product = "smon S \<lbrakk>structure\<rbrakk> \<Longrightarrow> (m::nat) * n = k";
val _ = check "two marks, fixed without a type: as not fixed"
  (msg' (fixing NONE ["G", "H"]) typed_product = msg typed_product);
val _ = check "one mark, fixed without a type: as not fixed"
  (msg' (fixing NONE ["S"]) nat_product = msg nat_product);
val _ = check "one mark, a part of the type not written: as not fixed"
  (msg' (fixing (partly "smon") ["S"]) nat_product = msg nat_product);
(*the concept of G and H is known, so the lines hide the views, which reading puts back*)
val _ = check "two marks, a part of the types not written: ambiguous"
  (msg' (fixing (partly "grp") ["G", "H"]) typed_product = cat_lines
    ["Ambiguous notation \"\<otimes>\"",
     "Candidates:",
     "  mon.mult G  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp G\", if G :: 'a grp)",
     "  mon.mult H  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp H\", if H :: 'a grp)",
     "Please write one of the above terms"]);
val _ = check "the first of these lines reads as it says"
  (Syntax.read_prop (fixing (partly "grp") ["G", "H"])
      (two_marks ^ "mon.mult G (x::'a) y = z") aconv
    Syntax.read_prop ctxt "grp G \<Longrightarrow> grp H \<Longrightarrow> mon.mult (grp.mon G) (x::'a) y = z");
val sorted = SOME (Type (Proof_Context.intern_type ctxt "smon", [Type_Infer.anyT \<^sort>\<open>type\<close>]));
val _ = check "one mark, a part of the type with its sort only: as not fixed"
  (msg' (fixing sorted ["S"]) nat_product = msg nat_product);
val _ = check "a structure with a parameter, fixed without a type: as not fixed"
  (msg' (fixing NONE ["z", "f"]) ("grp (app z f) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = w") =
    msg ("grp (app z f) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = w"));
val _ = ["smon S\" (structure) for S", "smon S\" (structure) for S :: \"_ smon\""] |> List.app (fn s =>
  check ("a command: " ^ s)
    (case run \<^theory> ("lemma \"(m::nat) * n = k\" if \"" ^ s) of
      SOME got => String.isPrefix "Ambiguous notation \"*\"" got
    | NONE => false));
(*the mark of a variable of fix gives it its whole type, so that the proof after it cannot give
  the variable another type than the mark has*)
val _ = check "fix with a part of the type not written"
  (case run \<^theory>
      ("lemma True proof - fix S :: \"_ smon\" (structure) assume \"smon.smult S (0::nat) 0 = 0\"") of
    SOME got => String.isPrefix "Type unification failed" got
  | NONE => false);
(*printing: what would be read as the operation of S, or not at all, is not printed bare*)
val _ =
  let
    val ctxt1 = fixing (partly "smon") ["S"];
    val marked =
      Proof_Context.add_statement_marks
        (Proof_Context.parsed_marks [Syntax.parse_prop ctxt1 "smon S \<lbrakk>structure\<rbrakk>"]) ctxt1;
    val printed =
      Protocol_Message.clean_output (Syntax.string_of_term marked \<^term>\<open>times (m::nat) n\<close>);
  in check ("times under the mark prints as " ^ quote printed) (printed <> "m * n") end;
val written_H = "(x::'a) \<otimes>\<^bsub>H\<^esub> y = z";
val _ = check "a subscript, fixed without a type: as not fixed"
  (msg' (fixing NONE ["H"]) written_H = msg written_H);
val _ = check "a subscript, a part of the type not written: by the concept of what is written"
  (Syntax.read_prop (fixing (partly "grp") ["H"]) written_H aconv
    Syntax.read_prop ctxt "mon.mult (grp.mon H) (x::'a) y = z");
val _ = check "fixed with its type: reads"
  (Syntax.read_prop (fixing (SOME (Syntax.read_typ ctxt "nat smon")) ["S"])
      "smon S \<lbrakk>structure\<rbrakk> \<Longrightarrow> (m::nat) * n = k" aconv
    Syntax.read_prop ctxt "smon S \<Longrightarrow> smon.smult S (m::nat) n = k");
(*a mark by the concept of a major parent: the condition gives the type the mark reads the
  structure by, and writing it there reads*)
val _ = check "a mark by a parent's concept: ambiguous"
  (msg "grp G \<Longrightarrow> mon G \<lbrakk>structure\<rbrakk> \<Longrightarrow> mon H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z" = cat_lines
    ["Ambiguous notation \"\<otimes>\"",
     "Candidates:",
     "  mon.mult (grp.mon G)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"mon G\", if G :: 'a mon)",
     "  mon.mult H            : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"mon H\", if H :: 'a mon)",
     "Please write one of the above terms"]);
val _ = check "the same, G typed in the mark as the condition says: reads"
  (reads_prop ctxt "grp G \<Longrightarrow> mon (G::'a mon) \<lbrakk>structure\<rbrakk> \<Longrightarrow> mon H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "grp (G::'a grp) \<Longrightarrow> mon (grp.mon G) \<Longrightarrow> mon H \<Longrightarrow> mon.mult (grp.mon G) (x::'a) y = z");
\<close>

section \<open>A written structure whose type is known only after inference: no candidate fits
  (notation plan 10.1 "类型已定、但没有候选对得上")\<close>

ML \<open>
val ctxt = \<^context>;
(*the lines apply the candidates to the copies of the written structure; only the candidates on
  the structure's type, at that type; a name written with a structure is never a variable, so
  there is no hint*)
val _ = check_text "a written structure, no candidate fits"
  (SOME (message (fn () => Syntax.read_prop ctxt
    "(x::nat) \<in> carrier\<^bsub>H\<^esub> \<and> H = (K::bool grp)")))
  (SOME (cat_lines
    ["The name \"carrier\<^bsub>H\<^esub>\" cannot be resolved: no candidate fits its type \"nat set\"",
     "Candidates:",
     "  mon.carrier (grp.mon H)  : bool set"]));
(*no candidate on the structure's type: as where the type is known at reading (R2.2)*)
val _ = check_text "a written structure whose type, known only after inference, has no concept"
  (SOME (message (fn () => Syntax.read_prop ctxt
    "(x::nat) \<in> carrier\<^bsub>H\<^esub> \<and> H = (K::bool smon)")))
  (SOME "The name \"carrier\<^bsub>H\<^esub>\" cannot be resolved: no concept with the type \"bool smon\" of \"H\" provides \"carrier\"");
(*the place of a structure read by type has the sort concept, which every candidate's type of
  the structure has (E2, the anti-unifier): a type of no concept is Isabelle's type error*)
val _ = check_text "a written structure read by type: the sort concept"
  (Option.map (fn m => if String.isPrefix "Type unification failed: No type arity list :: concept\n" m then "" else m)
    (SOME (message (fn () => Syntax.read_prop ctxt
      "(x::nat) \<in> carrier\<^bsub>H\<^esub> \<and> H = (K::bool list)"))))
  (SOME "");
(*the concept C of k\<^bsub>C K\<^esub> in printing: of the concepts that give the row, here grp
  and its refinement cgrp, the most general by which it reads back (P1.1)*)
val _ = prints ctxt "carrier\<^bsub>grp K\<^esub>" (Syntax.read_term ctxt "mon.carrier (grp.mon (K::bool grp))");
\<close>

section \<open>For a clause of a header: each proposition a statement of its own (design 6)\<close>

ML \<open>
val ctxt = \<^context>;
fun check_together c ss = Syntax.check_props c (map (Syntax.parse_prop c) ss);
val batch = ["grp G \<lbrakk>structure\<rbrakk>", "(x::'a) \<otimes> y = y \<otimes> x"];
val _ = check "one statement: the mark of one proposition governs the other"
  (map2 (curry (op aconv)) (check_together ctxt batch)
    (check_together ctxt ["grp G", "mon.mult (grp.mon G) (x::'a) y = mon.mult (grp.mon G) y x"])
   = [true, true]);
val got = message (fn () => check_together (Proof_Context.separate_statements ctxt) batch);
val _ = check ("separate statements: the mark governs only its own proposition: " ^ quote got)
  (String.isPrefix "Notation \"\<otimes>\"" got andalso String.isSubstring "no implicit structure here provides it" got);
val _ = check "separate statements: a mark in the proposition itself"
  (map2 (curry (op aconv))
    (check_together (Proof_Context.separate_statements ctxt)
      ["grp G", "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = y \<otimes> x"])
    (check_together ctxt
      ["grp G", "grp G \<Longrightarrow> mon.mult (grp.mon G) (x::'a) y = mon.mult (grp.mon G) y x"])
   = [true, true]);
\<close>

section \<open>(structure) on a variable of a for (12.4)\<close>

ML \<open>
val ctxt = \<^context>;
fun refusal vars = message (fn () => Concept_Notation.refuse_structure_in_for ctxt "for" vars);
val _ = check "a structure in a for"
  (refusal [(\<^binding>\<open>G\<close>, SOME "'a grp", Structure Position.no_range)] =
    "Marking \"G\" as an implicit structure is not allowed in \"for\"");
val _ = check "no type"
  (refusal [(\<^binding>\<open>G\<close>, NONE, Structure Position.no_range)] =
    "The variable \"G\" marked with \"(structure)\" must be annotated with its type");
val _ = check "the type _"
  (refusal [(\<^binding>\<open>G\<close>, SOME "_", Structure Position.no_range)] =
    "The variable \"G\" marked with \"(structure)\" must be annotated with its type");
val _ = check "no concept type"
  (refusal [(\<^binding>\<open>G\<close>, SOME "nat", Structure Position.no_range)] =
    "The variable \"G\" marked with \"(structure)\" must have a concept type, but its type is \"nat\"");
val _ = check "no (structure)"
  (refusal [(\<^binding>\<open>G\<close>, SOME "'a grp", NoSyn), (\<^binding>\<open>x\<close>, NONE, NoSyn)] = "(none)");
\<close>


section \<open>A structure term of a mark has one type where it is written and in the candidates (5.5)\<close>

consts fg :: "'a grp"
consts pw :: "nat \<Rightarrow> 'a grp"
consts fs :: "'a smon"
consts fh :: "'a grp"
consts fz :: "'a grp" (\<open>\<ff>\<close>)

ML \<open>
val ctxt = \<^context>;
fun msg s = message (fn () => Syntax.read_prop ctxt s);
fun type_variables s = length (Term.add_tfrees (Syntax.read_prop ctxt s) []);
val _ = check "a constant of a type not fixed by its arguments, at both places"
  (reads_prop ctxt "grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "grp (fg :: 'a grp) \<Longrightarrow> mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z");
val _ = check "two occurrences, operands not typed: one type variable"
  (length (Term.add_tfrees (Syntax.read_prop ctxt "grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<otimes> y = y \<otimes> x") []) = 1);
val _ = check "a mark by the parent's concept"
  (reads_prop ctxt "mon fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "mon (grp.mon (fg :: 'a grp)) \<Longrightarrow> mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z");
val _ = check "a compound structure term"
  (reads_prop ctxt "grp (pw n) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "grp (pw n :: 'a grp) \<Longrightarrow> mon.mult (grp.mon (pw n :: 'a grp)) (x::'a) y = z");
(*the structure term in the candidates of a placeholder is its constrained text, an argument of
  the placeholder: stage -1 decides by its type, as on an undeclared variable*)
val _ = check "the placeholder path"
  (reads_prop ctxt "smon fs \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) * y = z"
    "smon (fs :: 'a smon) \<Longrightarrow> smon.smult (fs :: 'a smon) (x::'a) y = z");
val _ = check "the operands of type nat: ambiguous"
  (msg "smon fs \<lbrakk>structure\<rbrakk> \<Longrightarrow> (m::nat) * n = k" = cat_lines
    ["Ambiguous notation \"*\"",
     "Candidates:",
     "  smon.smult fs  : nat \<Rightarrow> nat \<Rightarrow> nat    (from \"smon fs\", if fs :: nat smon)",
     "  times          : nat \<Rightarrow> nat \<Rightarrow> nat    (without a structure)",
     "Please write one of the above terms"]);
val _ = check "the operands open: B7"
  (msg "smon fs \<lbrakk>structure\<rbrakk> \<Longrightarrow> x * y = z" = cat_lines
    ["Ambiguous notation \"*\"",
     "Candidates:",
     "  smon.smult fs  : ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a           (from \"smon fs\")",
     "  times          : ?'a::times \<Rightarrow> ?'a \<Rightarrow> ?'a    (without a structure)",
     "Please annotate an operand with its type"]);
val _ = check "two occurrences: the first decides the type of the structure, the second is times"
  (reads_prop ctxt "smon fs \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) * y = z \<Longrightarrow> (m::nat) * n = k"
    "smon (fs :: 'a smon) \<Longrightarrow> smon.smult (fs :: 'a smon) (x::'a) y = z \<Longrightarrow> (m::nat) * n = k");
val _ = check "a constant and an undeclared variable: ambiguous"
  (msg "grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z" = cat_lines
    ["Ambiguous notation \"\<otimes>\"",
     "Candidates:",
     "  mon.mult fg           : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp fg\", if fg :: 'a grp)",
     "  mon.mult (grp.mon H)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp H\", if H :: 'a grp)",
     "Please write one of the above terms"]);
val _ = check "the same, the constant typed: its reading"
  (reads_prop ctxt "grp (fg :: 'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "grp (fg :: 'a grp) \<Longrightarrow> grp H \<Longrightarrow> mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z");
(*neither source is left out for the other: both have open types*)
val _ = check "two constants: ambiguous"
  (msg "grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp fh \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z" = cat_lines
    ["Ambiguous notation \"\<otimes>\"",
     "Candidates:",
     "  mon.mult fg  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp fg\", if fg :: 'a grp)",
     "  mon.mult fh  : 'a \<Rightarrow> 'a \<Rightarrow> 'a    (from \"grp fh\", if fh :: 'a grp)",
     "Please write one of the above terms"]);
val _ = check "the same, the first constant typed: its reading"
  (reads_prop ctxt "grp (fg :: 'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp fh \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "grp (fg :: 'a grp) \<Longrightarrow> grp fh \<Longrightarrow> mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z");
val _ = check "the type that the first occurrence gives the structure decides the second"
  (reads_prop ctxt
    "grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> mon (M::nat mon) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z \<Longrightarrow> (n::nat) \<otimes> m = k"
    "grp (fg :: 'a grp) \<Longrightarrow> mon (M::nat mon) \<Longrightarrow> mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z \<Longrightarrow> mon.mult M (n::nat) m = k");
val _ = check "the same with one occurrence"
  (reads_prop ctxt
    "grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> mon (M::nat mon) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "grp (fg :: 'a grp) \<Longrightarrow> mon (M::nat mon) \<Longrightarrow> mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z");
(*marks on one structure term share their inference parameters (5.5)*)
val _ = check "two marks on a constant, the parent's concept first: one type variable"
  (type_variables "mon fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z" = 1);
val _ = check "the same, the parent's concept second"
  (type_variables "grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> mon fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z" = 1);
val _ = check "two marks on a constant, the refinement second: one type variable"
  (type_variables "grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> cgrp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<odot> y = z" = 1);
val _ = check "the same, the refinement first"
  (type_variables "cgrp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<odot> y = z" = 1);
val _ = check "the structure written at the occurrence"
  (reads_prop ctxt "grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes>\<^bsub>fg\<^esub> y = z"
    "grp (fg :: 'a grp) \<Longrightarrow> mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z");
(*the separate inference fails, as the type of fg is that of msub's argument only through a view*)
val _ = check "a structure typed only through a view"
  (reads_prop ctxt "mon (msub fg UNIV) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "mon (msub (grp.mon (fg :: 'a grp)) UNIV) \<Longrightarrow> mon.mult (msub (grp.mon (fg :: 'a grp)) UNIV) (x::'a) y = z");
(*read from an ML string, a constant written by its notation has no position constraint, so only
  zone D's constraints tie its two places*)
val _ = check "a constant written by its notation"
  (reads_prop ctxt "grp \<ff> \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "grp (fz :: 'a grp) \<Longrightarrow> mon.mult (grp.mon (fz :: 'a grp)) (x::'a) y = z");
(*a message of the check folds an operation on a linked structure term: the structure's own term
  stays in the sources for printing*)
val got = msg "grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = (z::nat)";
val _ = check ("a message of the check prints an operation on a linked constant in notation, got: " ^ got)
  (String.isSubstring "x \<otimes> y" got);
val got = msg "grp (pw m) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = (z::nat)";
val _ = check ("the same on a linked compound structure term, got: " ^ got)
  (String.isSubstring "x \<otimes> y" got);
(*the stock coercion pass at -100 renames the parameters of the batch, the structure's text with
  them*)
val coerce = Config.put Subtyping.coercion_enabled true ctxt;
val _ = check "with coercions: the placeholder path"
  (reads_prop coerce "smon fs \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) * y = z"
    "smon (fs :: 'a smon) \<Longrightarrow> smon.smult (fs :: 'a smon) (x::'a) y = z");
val _ = check "with coercions: the type that the first occurrence gives the structure"
  (reads_prop coerce
    "grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> mon (M::nat mon) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z \<Longrightarrow> (n::nat) \<otimes> m = k"
    "grp (fg :: 'a grp) \<Longrightarrow> mon (M::nat mon) \<Longrightarrow> mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z \<Longrightarrow> mon.mult M (n::nat) m = k");
\<close>

text \<open>A mark of the context on the same structure term shares its type (5.5).\<close>

lemma assumes "grp (fg :: 'a grp)" (structure) shows True
proof -
  ML_val \<open>
    val _ = check "a mark on a constant in the context and one in the statement: one type"
      (reads_prop \<^context> "grp fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
        "grp (fg :: 'a grp) \<Longrightarrow> mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z");
  \<close>
  show ?thesis ..
qed

text \<open>Two refinements whose sorts neither contains the other on one structure term: the type that
  their marks share is one inference parameter of the meet of the sorts (5.5).\<close>

concept 'a mo1 = "('a::order) mon" + assumes mo1_triv: "True"
concept 'a mz1 = "('a::zero) mon" + assumes mz1_triv: "True"

ML \<open>
val ctxt = \<^context>;
val meet =
  "mo1 (grp.mon (fg :: ('a::{order,zero}) grp)) \<Longrightarrow> mz1 (grp.mon (fg :: 'a grp)) \<Longrightarrow> " ^
  "mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z";
val _ = check "two refinements of incomparable sorts on a constant: the meet"
  (reads_prop ctxt
    "mo1 fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> mz1 fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a::{order,zero}) \<otimes> y = z" meet);
val _ = check "the same, the operands not typed"
  (reads_prop ctxt "mo1 fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> mz1 fg \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<otimes> y = z" meet);
\<close>


section \<open>An (is \<dots>) pattern is read with the marks of its statement (4.8)\<close>

ML \<open>
val thy = \<^theory>;
val _ = check "a pattern after a statement whose head has the mark"
  (run thy "lemma fixes G :: \"'a grp\" (structure) shows \"x \<otimes> y = x \<otimes> y\" (is \"?a \<otimes> ?b = _\") by (rule refl)" = NONE);
val _ = check "a pattern after a proposition with the mark in it"
  (run thy "notepad begin fix G :: \"'a grp\" have \"grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<otimes> y = x \<otimes> y\" (is \"_ \<Longrightarrow> ?a \<otimes> _ = _\") by (rule refl) end" = NONE);
val _ = check "a pattern of a long statement"
  (run thy "lemma assumes \"grp G\" (structure) and \"x \<otimes> y = z\" (is \"?a \<otimes> _ = _\") shows True by simp" = NONE);
val _ = check "a pattern with nothing but = is not affected, and binds the term read with the mark"
  (run thy "lemma fixes G :: \"'a grp\" (structure) shows \"x \<otimes> y = x \<otimes> y\" (is \"?l = _\") proof - show \"?l = mon.mult (grp.mon G) x y\" by (rule refl) qed" = NONE);
val _ = check "the statement's own mark comes after the proof block's: both provide the key"
  (run thy "notepad begin fix G H :: \"'a grp\" assume \"grp G\" (structure) have \"grp H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = x \<otimes> y\" (is \"_ \<Longrightarrow> ?a \<otimes> _ = _\") by (rule refl) end" = NONE);
val _ = check "a pattern before the mark in a long statement: the mark governs the whole statement"
  (run thy "lemma assumes \"x \<otimes> y = z\" (is \"?a \<otimes> _ = _\") and \"grp G\" (structure) shows True by simp" = NONE);
\<close>

section \<open>A structure clause with (is ?X): ?X stands for the structure in the statement until the
  variable is bound again, and is bound to it in the proof (STRUCTURE_IS_PLAN, fable/structure_is.md,
  fable/structure_is_scope.md)\<close>

text \<open>Two concepts with the same symbol, beside that of \<open>mon\<close>: only the structure decides
  between them.\<close>

concept 'a mg = mm :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl "\<otimes>" 70) + assumes mg_triv: "True"
concept 'a mh = hm :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl "\<otimes>" 70) + assumes mh_triv: "True"

axiomatization qf :: "'a mg \<Rightarrow> 'a mg" and nrm :: "'a set \<Rightarrow> bool"
  and quot :: "'a set \<Rightarrow> 'a grp" and qfree :: "'b set \<Rightarrow> 'a grp"

ML \<open>
val ctxt = \<^context>;
fun same_rule thm s = Thm.prop_of thm aconv Logic.varify_global (Syntax.read_prop ctxt s);
(*the assumptions of the statement being proved: those expected, read here, and without a
  schematic type variable*)
fun assms_are ctxt expected =
  let val props = map Thm.prop_of (Proof_Context.get_thms ctxt "assms") in
    eq_list (op aconv) (props, map (Syntax.read_prop ctxt) expected) andalso
    not (exists (Term.exists_type (Term.exists_subtype Term.is_TVar)) props)
  end;
(*the term that the variable xi is bound to has no schematic type variable*)
fun bound_without_tvars ctxt xi =
  (case Vartab.lookup (Variable.binds_of ctxt) xi of
    SOME (_, t) => not (Term.exists_type (Term.exists_subtype Term.is_TVar) t)
  | NONE => false);
\<close>

lemma fixes G :: "'a mg" and x y :: 'a structure "qf G" :: "'a mg" (is ?X)
  assumes "x \<otimes>\<^bsub>?X\<^esub> y = y" shows "x \<otimes>\<^bsub>?X\<^esub> y = y"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "a shared symbol on ?X: the conclusion reads it as on the structure"
      (reads ctxt "?thesis" "mg.mm (qf G) x y = y");
    val _ = check "and so does an assumption after the clause"
      (assms_are ctxt ["mg.mm (qf G) x y = y"]);
    val _ = check "?X in the proof: the structure, without a schematic type variable"
      (reads ctxt "?X" "qf G" andalso bound_without_tvars ctxt ("X", 0));
    val _ = check "the symbol on ?X in the proof"
      (reads ctxt "x \<otimes>\<^bsub>?X\<^esub> y" "mg.mm (qf G) x y");
  \<close>
  show ?thesis by (rule assms)
qed

text \<open>Statement abbreviations and structure bindings share one scope. A right-hand
  side used only in the proof also sees the statement's marks.\<close>

lemma fixes G :: "'a mg" and x y :: 'a
  abbrevs ?K = "qf G"
  structure "?K" :: "'a mg" (is ?X)
  abbrevs ?u = "x \<otimes>\<^bsub>?X\<^esub> y" and ?v = "x \<otimes> y"
  shows "?u = mg.mm (qf G) x y"
proof -
  ML_val \<open>
    val _ = check "a structure over a statement abbreviation"
      (reads \<^context> "?X" "qf G");
    val _ = check "a proof-only abbreviation read under the statement mark"
      (reads \<^context> "?v" "mg.mm (qf G) x y");
  \<close>
  show ?thesis by (rule refl)
qed

lemma fixes G H :: "'a mg"
  abbrevs ?X = "True"
  structure "G" :: "'a mg" (is ?X)
  abbrevs ?Y = "?X" and ?X = "H"
  shows "?Y = G \<and> ?X = H"
proof -
  show "?Y = G \<and> ?X = H" by simp
qed

text \<open>A pattern of a later assumes ends the replacement, as in the proof\<close>

lemma fixes G H :: "'a mg"
  structure "G" :: "'a mg" (is ?X)
  assumes "H = H" (is "_ = ?X")
  shows "?X = H"
proof -
  ML_val \<open>
    val _ = check "a later pattern on ?X: the statement and the proof agree"
      (reads \<^context> "?thesis" "H = H" andalso reads \<^context> "?X" "H");
  \<close>
  show ?thesis by (rule refl)
qed

context fixes G :: "'a mg" abbrevs ?K = "qf G" structure "?K" :: "'a mg" begin
lemma "x \<otimes> y = mg.mm (qf G) x y" by (rule refl)
end

text \<open>A right-hand side is a statement of its own: its mark governs it alone, after the marks
  of the statement.\<close>

lemma fixes G H :: "'a mg" and x y :: 'a
  structure "G" :: "'a mg"
  abbrevs ?u = "mg H \<lbrakk>structure\<rbrakk> \<longrightarrow> x \<otimes> y = x" and ?v = "x \<otimes> y"
  shows True
proof -
  ML_val \<open>
    val _ = check "the statement's mark comes before that of a right-hand side"
      (reads \<^context> "?u" "mg H \<longrightarrow> mg.mm G x y = x");
    val _ = check "the mark of a right-hand side does not govern the next one"
      (reads \<^context> "?v" "mg.mm G x y");
  \<close>
  show ?thesis by (rule TrueI)
qed

lemma fixes G H :: "'a mg" and x y :: 'a
  abbrevs ?u = "mg H \<lbrakk>structure\<rbrakk> \<longrightarrow> x \<otimes> y = x"
    and ?v = "mg G \<lbrakk>structure\<rbrakk> \<longrightarrow> x \<otimes> y = x"
  shows True
proof -
  ML_val \<open>
    val _ = check "each right-hand side with its own mark"
      (reads \<^context> "?u" "mg H \<longrightarrow> mg.mm H x y = x" andalso
        reads \<^context> "?v" "mg G \<longrightarrow> mg.mm G x y = x");
  \<close>
  show ?thesis by (rule TrueI)
qed

text \<open>A right-hand side that is entirely a mark: the mark is written after a term of the text, as
  under a connective, and governs that right-hand side alone (fable/whole_mark_rhs.md).\<close>

lemma fixes G :: "'a mg" and x y :: 'a
  abbrevs ?g = "mg G \<lbrakk>structure\<rbrakk>"
  shows "?g \<longrightarrow> x \<otimes> y = x"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "a whole mark as a right-hand side, used in the conclusion"
      (reads_prop ctxt "?thesis" "mg G \<longrightarrow> mg.mm G x y = x" andalso reads ctxt "?g" "mg G" andalso
       bound_without_tvars ctxt ("g", 0));
  \<close>
  oops

lemma fixes G :: "'a mg" and x y :: 'a
  abbrevs ?g = "mg G \<lbrakk>structure\<rbrakk>"
  assumes "?g"
  shows "x \<otimes> y = x \<otimes> y"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "a whole mark as a right-hand side, used as an assumption, as written out"
      (assms_are ctxt ["mg G"] andalso reads_prop ctxt "?thesis" "mg.mm G x y = mg.mm G x y" andalso
       reads ctxt "?g" "mg G");
  \<close>
  oops

lemma fixes G H :: "'a mg" and x y :: 'a
  abbrevs ?u = "mg H \<lbrakk>structure\<rbrakk> \<longrightarrow> x \<otimes> y = x"
  assumes "?u"
  structure "G" :: "'a mg"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "a used right-hand side with its mark: the binding agrees with its use"
      (assms_are ctxt ["mg H \<longrightarrow> mg.mm H x y = x"] andalso
       reads ctxt "?u" "mg H \<longrightarrow> mg.mm H x y = x");
  \<close>
  show ?thesis by (rule TrueI)
qed

lemma fixes G :: "'a mg"
  abbrevs ?g = "mg G \<lbrakk>structure\<rbrakk>"
  shows True
proof -
  ML_val \<open>
    val _ = check "a whole mark as a right-hand side gives the proof no mark"
      (let val {block, outer, ...} = Proof_Context.marks_of \<^context>
       in null block andalso null outer end andalso reads \<^context> "?g" "mg G");
  \<close>
  show ?thesis by (rule TrueI)
qed

ML \<open>
val thy = \<^theory>;
val statement = "lemma fixes G :: \"'a mg\" and x y :: 'a ";
val _ = check_text "a whole mark as a right-hand side does not govern its sibling"
  (run thy (statement ^ "abbrevs ?g = \"mg G \<lbrakk>structure\<rbrakk>\" and ?v = \"x \<otimes> y\" shows True oops"))
  (SOME (no_structure ^ "At command \"lemma\""));
(*a structure marked as a whole right-hand side: the error of the same mark under a connective*)
val _ = ["G \<lbrakk>structure\<rbrakk>", "(G :: 'a mg) \<lbrakk>structure\<rbrakk>"] |> List.app (fn rhs =>
  let
    val alone = run thy (statement ^ "abbrevs ?K = \"" ^ rhs ^ "\" shows True oops");
    val written = run thy (statement ^ "shows \"" ^ rhs ^ " \<and> True\" oops");
  in check ("a marked structure as a whole right-hand side: " ^ rhs) (is_some alone andalso alone = written) end);
\<close>

text \<open>A variable bound by \<open>let\<close>, in a written structure, reads as its term written out there
  (fable/bound_structure.md).\<close>

notepad
begin
  fix G :: "'a mg" and x y :: 'a
  let ?B = "mg (qf G)" and ?S = "qf G" and ?T = "True"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "a bound variable for C K"
      (reads ctxt "x \<otimes>\<^bsub>?B\<^esub> y" "mg.mm (qf G) x y");
    val _ = check "a bound variable for K"
      (reads ctxt "x \<otimes>\<^bsub>?S\<^esub> y" "mg.mm (qf G) x y");
    val written = message (fn () => Syntax.read_term ctxt "x \<otimes>\<^bsub>True\<^esub> y");
    val _ = check "a bound variable for no structure: the message of its term written"
      (written <> "(none)" andalso
        message (fn () => Syntax.read_term ctxt "x \<otimes>\<^bsub>?T\<^esub> y") = written);
  \<close>
end

notepad
begin
  let ?F = "fg"
  ML_val \<open>
    val _ = check "a bound term with a schematic type variable under a mark: one type variable"
      (reads_prop \<^context> "grp ?F \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
        "grp (fg :: 'a grp) \<Longrightarrow> mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z");
  \<close>
end

text \<open>A bound term with a type variable not in its type is closed over it by a binder of an
  itself type (Term.close_schematic_term): a TYPE argument gives that binder its type first.\<close>

notepad
begin
  let ?Q = "qfree {}"
  ML_val \<open>
    val _ = check "a bound term applied to TYPE(nat): as written out"
      (reads_prop \<^context>
        "grp (?Q TYPE(nat)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes>\<^bsub>?Q TYPE(nat)\<^esub> y = z"
        "grp (qfree ({}::nat set)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes>\<^bsub>qfree ({}::nat set)\<^esub> y = z");
  \<close>
end

text \<open>A marked variable bound to an instance reads as the instance written out, a proposition
  that says its concept (5.10).\<close>

notepad
begin
  fix G1 G2 :: "'a mon" and H :: "'a set"
  let ?Q = "s8 G1 G2 H"
  ML_val \<open>
    val _ = check "a marked variable bound to an instance: as written out"
      (reads_prop \<^context> "?Q \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
        "s8 G1 G2 H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z");
  \<close>
end

ML \<open>
val thy = \<^theory>;
fun error_of text = run thy text;
(*each proof confirms the reading written after "shows"*)
val _ = check_text "two structures of one concept: each subscript its own"
  (error_of
    ("lemma fixes G H :: \"'a mg\" structure \"qf G\" :: \"'a mg\" (is ?X) and \"qf H\" :: \"'a mg\" (is ?Y) " ^
      "shows \"x \<otimes>\<^bsub>?X\<^esub> y = mg.mm (qf G) x y \<and> x \<otimes>\<^bsub>?Y\<^esub> y = mg.mm (qf H) x y\" by simp"))
  NONE;
val _ = check_text "a later structure of the same clause uses ?X"
  (error_of
    ("lemma fixes G :: \"'a mg\" structure \"qf G\" :: \"'a mg\" (is ?X) and \"qf ?X\" :: \"'a mg\" (is ?Y) " ^
      "shows \"x \<otimes>\<^bsub>?Y\<^esub> y = mg.mm (qf (qf G)) x y\" by (rule refl)"))
  NONE;
val _ = check_text "?X is read with the earlier marks of the statement"
  (error_of
    ("lemma fixes G :: \"'a grp\" and a :: 'a " ^
      "structure \"G\" :: \"'a grp\" and \"shift (a \<otimes> a) G\" :: \"'a grp\" (is ?S) " ^
      "shows \"x \<otimes>\<^bsub>?S\<^esub> y = mon.mult (grp.mon (shift (mon.mult (grp.mon G) a a) G)) x y\" " ^
      "by (rule refl)"))
  NONE;
val _ = check_text "a variable of the structure that no fixes declares: one free variable of the goal"
  (error_of
    ("lemma structure \"qf G\" :: \"'a mg\" (is ?X) " ^
      "shows \"x \<otimes>\<^bsub>?X\<^esub> y = mg.mm (qf G) x y\" by (rule refl)"))
  NONE;
val _ = check_text "a lemma in a concept's block takes the clause"
  (error_of
    ("context mg begin lemma structure \"qf \<S>\" :: \"'a mg\" (is ?X) " ^
      "shows \"x \<otimes>\<^bsub>?X\<^esub> y = x \<otimes>\<^bsub>qf \<S>\<^esub> y\" by (rule refl) end"))
  NONE;
val _ = check_text "and a lemma in context ... begin"
  (error_of
    ("context fixes G :: \"'a mg\" begin lemma structure \"qf G\" :: \"'a mg\" (is ?X) " ^
      "shows \"x \<otimes>\<^bsub>?X\<^esub> y = mg.mm (qf G) x y\" by (rule refl) end"))
  NONE;

(*the statement is typed once, with the structure written out for each ?X*)
val _ = check_text "without (is ...): the type of N from an assumption"
  (error_of "lemma fixes N assumes \"nrm (N::nat set)\" structure \"qfree N\" :: \"'a grp\" shows True by simp")
  NONE;
val _ = check_text "with (is ...) the same"
  (error_of
    "lemma fixes N assumes \"nrm (N::nat set)\" structure \"qfree N\" :: \"'a grp\" (is ?Q) shows True by simp")
  NONE;

val _ = check "(is \"qf ?Z\"): only a schematic variable stands after is"
  (case error_of "lemma fixes G :: \"'a mg\" structure \"qf G\" :: \"'a mg\" (is \"qf ?Z\") shows True by simp" of
    SOME msg => String.isPrefix "Outer syntax error" msg
  | NONE => false);
val _ = check "(is \"?X\"): nor a quoted one"
  (case error_of "lemma fixes G :: \"'a mg\" structure \"qf G\" :: \"'a mg\" (is \"?X\") shows True by simp" of
    SOME msg => String.isPrefix "Outer syntax error" msg
  | NONE => false);
val _ = check_text "a structure with a schematic variable and (is ?X): refused as an assumption with one"
  (error_of
    ("schematic_goal fixes x y :: 'a structure \"qf ?G\" :: \"'a mg\" (is ?X) " ^
      "shows \"x \<otimes>\<^bsub>?X\<^esub> y = x \<otimes>\<^bsub>?X\<^esub> y\" by (rule refl)"))
  (SOME "Unbound schematic variable: ?G\nAt command \"schematic_goal\"");
val _ = check_text "?X before the clause is not replaced: Isabelle's own error"
  (error_of "lemma fixes G :: \"'a mg\" assumes \"P ?X\" structure \"qf G\" :: \"'a mg\" (is ?X) shows True by simp")
  (SOME "Unbound schematic variable: ?X\nAt command \"lemma\"");
val _ = check_text "context ... begin refuses (is ?X), as the (is ...) of assumes there"
  (error_of "context fixes G :: \"'a mg\" structure \"qf G\" :: \"'a mg\" (is ?X) begin end")
  (SOME "Illegal term bindings in context element\nAt command \"context\"");
val _ = check_text "a locale refuses the structure clause itself"
  (error_of "locale L = fixes G :: \"'a mg\" structure \"qf G\" :: \"'a mg\" (is ?X)")
  (SOME "Marking \"qf G\" as an implicit structure is not allowed in \"locale\"\nAt command \"locale\"");
val _ = check "a concept's header has no structure clause"
  (case error_of "concept 'a mk = km :: \"'a\" + assumes mk_triv: \"True\" structure \"G\" :: \"'a mg\" (is ?X)" of
    SOME msg => String.isPrefix "Bad syntax" msg
  | NONE => false);
val _ = check "Isabelle's own (is ...) of assumes binds after the statement: the symbol undecided"
  (case error_of
      "lemma fixes G :: \"'a mg\" assumes \"mg (qf G)\" (is \"mg ?X\") shows \"x \<otimes>\<^bsub>?X\<^esub> y = y\" by simp" of
    SOME msg => String.isPrefix "Ambiguous notation" msg
  | NONE => false);
\<close>

lemma fixes N structure "qfree N" :: "'a grp" (is ?Q) assumes "nrm (N::nat set)" and "grp ?Q"
  shows True
proof -
  ML_val \<open>
    val _ = check "a type of N from an assumption after the clause: one typing"
      (assms_are \<^context>
        ["nrm (N::nat set)", "grp (qfree (N::nat set) :: 'a grp)"]);
  \<close>
  show ?thesis ..
qed

lemma fixes N structure "qfree N" :: "'a grp" (is ?Q) assumes "R (y::'b)" and "grp ?Q"
  shows True
proof -
  ML_val \<open>
    val _ = check "a type variable written after the clause is not the one of N"
      (not (member (op =) (Term.add_tfree_names (Syntax.read_term \<^context> "N") []) "'b"));
  \<close>
  show ?thesis ..
qed

text \<open>A type that neither the written type, nor the variables of the structure, nor a type
  written in it fixes is open at each use of ?Q, as in the structure written out there\<close>

lemma structure "qfree {}" :: "'a grp" (is ?Q) assumes "grp ?Q" and "grp ?Q" shows True
proof -
  ML_val \<open>
    val _ = check "qfree {}: the two uses of ?Q at two types"
      (case map Thm.prop_of (Proof_Context.get_thms \<^context> "assms") of
        [a, b] => not (a aconv b)
      | _ => false);
  \<close>
  show ?thesis ..
qed

lemma structure "qfree ({} :: 'b set)" :: "'a grp" (is ?Q) assumes "grp ?Q" and "grp ?Q"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "qfree ({} :: 'b set): the type written in the structure ties the uses"
      (case map Thm.prop_of (Proof_Context.get_thms ctxt "assms") of
        [a, b] => a aconv b
      | _ => false);
    val _ = check "and ?Q in the proof"
      (reads ctxt "?Q" "qfree ({} :: 'b set) :: 'a grp");
  \<close>
  show ?thesis ..
qed

lemma fixes G :: "'a grp" structure "G" :: "'a mon" (is ?M) assumes "P ?M" shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "?M at the written type of the structure: the view put in"
      (assms_are ctxt ["P (grp.mon G)"]);
    val _ = check "and in the proof" (reads ctxt "?M" "grp.mon G");
  \<close>
  show ?thesis ..
qed

lemma structure "fg" :: "'a grp" (is ?F) assumes "Q ?F" and "(x::'a) \<otimes>\<^bsub>?F\<^esub> y = z"
  shows "(x::'a) \<otimes>\<^bsub>?F\<^esub> y = z"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "a constant structure: one type variable"
      (assms_are ctxt
        ["Q (fg :: 'a grp)", "mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z"] andalso
        reads ctxt "?thesis" "mon.mult (grp.mon (fg :: 'a grp)) (x::'a) y = z");
  \<close>
  show ?thesis by (rule assms(2))
qed

lemma structure "qf G" :: "'a mg" (is ?X) assumes "\<forall>G::'a mg. P G ?X"
  shows "\<forall>G::'a mg. P G ?X"
proof -
  ML_val \<open>
    val _ = check "?X under a binder of the name of a variable of the structure: not captured"
      (reads \<^context> "?thesis" "\<forall>H::'a mg. P H (qf G)");
  \<close>
  show ?thesis by (rule assms)
qed

lemma fixes G :: "'a mg" and x :: 'a structure "qf G" :: "'a mg" (is ?X)
  obtains y where "y = x \<otimes>\<^bsub>?X\<^esub> x"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val that = map Thm.prop_of (Proof_Context.get_thms ctxt "that");
    val _ =
      check ("obtains: ?X in its proposition; got " ^ commas (map (Syntax.string_of_term ctxt) that))
        (eq_list (op aconv)
          (that, [Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt)
            "?y = mg.mm (qf G) x x \<Longrightarrow> thesis"]));
  \<close>
  show thesis by (rule that) (rule refl)
qed

lemma fixes G :: "'a mg" structure "qf G" :: "'a mg" (is ?X) shows "G = G" (is "?X = _")
proof -
  ML_val \<open>
    val _ = check "?X in a pattern is not replaced, and its match is bound later"
      (reads \<^context> "?X" "G");
  \<close>
  show ?thesis by (rule refl)
qed

text \<open>Untyped fixes, and a type variable that only the type of the structure introduces: the
  statement has one typing, the variables in the term of \<open>?Q\<close> those elsewhere.\<close>

lemma fixes N and x assumes "nrm N" structure "quot N" :: "'a grp" (is ?Q)
  assumes "grp ?Q" and "x \<in> carrier\<^bsub>?Q\<^esub>" shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "untyped fixes: one typing, no schematic type variable"
      (assms_are ctxt
        ["nrm (N::'a set)", "grp (quot (N::'a set))",
          "(x::'a) \<in> mon.carrier (grp.mon (quot (N::'a set)))"]);
    val _ = check "untyped fixes: ?Q in the proof"
      (reads ctxt "?Q" "quot (N::'a set)" andalso bound_without_tvars ctxt ("Q", 0));
  \<close>
  show ?thesis ..
qed

lemma is_interleaved: fixes G H :: "'a mg"
  assumes "P G" structure "qf G" :: "'a mg" (is ?X) assumes "Q ?X"
  structure "qf H" :: "'a mg" (is ?Y) assumes "R ?X ?Y" shows True
  by simp

ML \<open>
val _ = check "fixes, assumes and structures interleaved: C ?X gives C K; a clause gives no premise"
  (same_rule @{thm is_interleaved}
    "P (G::'a mg) \<Longrightarrow> Q (qf G) \<Longrightarrow> R (qf G) (qf (H::'a mg)) \<Longrightarrow> True");

(*the statement of the lemma with untyped fixes above, as raw elements: plain strings without
  positions, given to Specification.theorem_cmd*)
val raw_state =
  Specification.theorem_cmd {verbose = false, long = true, kind = "lemma"} NONE (K I)
    Binding.empty_atts []
    [Element.Fixes [(Binding.name "N", NONE, NoSyn), (Binding.name "x", NONE, NoSyn)],
     Element.Assumes [(Binding.empty_atts, [("nrm N", [])])],
     Element.Structures [(("quot N", SOME "'a grp"), SOME ("Q", 0))],
     Element.Assumes
      [(Binding.empty_atts, [("grp ?Q", [])]),
       (Binding.empty_atts, [("x \<in> carrier\<^bsub>?Q\<^esub>", [])])]]
    (Element.Shows [(Binding.empty_atts, [("True", [])])])
    (Named_Target.theory_init \<^theory>);
val raw_ctxt = #context (Proof.goal raw_state);
val _ = check "raw elements without positions: one typing, no schematic type variable"
  (assms_are raw_ctxt
    ["nrm (N::'a set)", "grp (quot (N::'a set))",
      "(x::'a) \<in> mon.carrier (grp.mon (quot (N::'a set)))"]);
val _ = check "raw elements without positions: ?Q in the proof"
  (reads raw_ctxt "?Q" "quot (N::'a set)" andalso bound_without_tvars raw_ctxt ("Q", 0));
\<close>


section \<open>Term bindings of a rule (4.8, 9.1)\<close>

text \<open>A rule of the inductive family binds ?x after its for, in its conclusion and its premises,
  a marked one too; a right-hand side reads as if written at its uses, with the variables of the
  rule, and is closed with it.\<close>

inductive rt1 :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G H where
  a: "rt1 G H ?p" if "grp G" (structure) and "?p \<in> carrier" for x y abbrevs ?p = "x \<otimes> y"
| b: "rt1 G H ?p" if "grp H" (structure) and "x \<in> carrier" abbrevs ?p = "y \<otimes> x"
text \<open>in a marked premise; one binder at a use does not capture a variable of a right-hand side\<close>
inductive rt7 :: "'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G where
  a: "rt7 G (x \<otimes> y)" if "?g" (structure) abbrevs ?g = "grp G"
| b: "rt7 G x" if "grp G" (structure) and "\<forall>x. x \<otimes> ?p \<in> carrier" abbrevs ?p = "x"
text \<open>a mark in a right-hand side governs its rule, not the next one\<close>
inductive rt2 :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G H where
  a: "rt2 G H (x \<otimes> y)" if "?g \<and> True" abbrevs ?g = "grp G \<lbrakk>structure\<rbrakk>"
| b: "rt2 G H (x \<otimes> y)" if "grp H" (structure)
text \<open>a mark in a right-hand side used twice\<close>
inductive rt8 :: "'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G where
  a: "rt8 G (x \<otimes> y)" if "?g" and "?g \<longrightarrow> x \<in> carrier" abbrevs ?g = "grp G \<lbrakk>structure\<rbrakk>"
text \<open>a rule with bindings under the bracket\<close>
inductive rt3 :: "'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G where (structure "G" :: "'a grp")
  a: "rt3 G ?p" abbrevs ?p = "x \<otimes> y"
text \<open>the later of one name counts; an unused binding is not checked\<close>
inductive rt4 :: "'a grp \<Rightarrow> 'a \<Rightarrow> bool" for G where
  a: "rt4 G ?p" if "grp G" (structure) abbrevs ?p = "x" and ?u = "Suc True" and ?p = "x \<otimes> x"
inductive_set rt5 :: "'a grp \<Rightarrow> 'a set" for G where
  a: "?p \<in> rt5 G" if "grp G" (structure) abbrevs ?p = "x \<otimes> y"
text \<open>a binding of the context: the rule's own wins in the rule, the next rule sees the context's,
  and so does a right-hand side\<close>
context fixes G :: "'a grp" and z :: 'a abbrevs ?p = "z"
begin
inductive rt6 :: "'a \<Rightarrow> bool" where
  a: "rt6 ?p" if "grp G" (structure) abbrevs ?p = "x \<otimes> x"
| b: "rt6 ?p"
| c: "rt6 ?p" if "grp G" (structure) abbrevs ?p = "?p \<otimes> x"
end

ML \<open>
val ctxt = \<^context>;
fun same_rule thm s = Thm.prop_of thm aconv Logic.varify_global (Syntax.read_prop ctxt s);
fun on K x y = "mon.mult (grp.mon " ^ K ^ ") (" ^ x ^ "::'a) " ^ y;
val _ = check "in the conclusion and a premise, read with the rule's mark"
  (same_rule @{thm rt1.a}
    ("grp (G::'a grp) \<Longrightarrow> " ^ on "G" "x" "y" ^ " \<in> mon.carrier (grp.mon G) \<Longrightarrow> rt1 G H (" ^
      on "G" "x" "y" ^ ")"));
val _ = check "a free variable of a right-hand side is the rule's"
  (same_rule @{thm rt1.b}
    ("grp (H::'a grp) \<Longrightarrow> x \<in> mon.carrier (grp.mon H) \<Longrightarrow> rt1 G H (" ^ on "H" "y" "x" ^ ")"));
val _ = check "in a marked premise"
  (same_rule @{thm rt7.a} ("grp (G::'a grp) \<Longrightarrow> rt7 G (" ^ on "G" "x" "y" ^ ")"));
val _ = check "a binder at a use"
  (same_rule @{thm rt7.b}
    ("grp (G::'a grp) \<Longrightarrow> \<forall>y. " ^ on "G" "y" "x" ^ " \<in> mon.carrier (grp.mon G) \<Longrightarrow> rt7 G x"));
val _ = check "a mark in a right-hand side used twice"
  (same_rule @{thm rt8.a}
    ("grp (G::'a grp) \<Longrightarrow> (grp G \<longrightarrow> (x::'a) \<in> mon.carrier (grp.mon G)) \<Longrightarrow> rt8 G (" ^
      on "G" "x" "y" ^ ")"));
val _ = check "a mark in a right-hand side"
  (same_rule @{thm rt2.a} ("grp (G::'a grp) \<and> True \<Longrightarrow> rt2 G H (" ^ on "G" "x" "y" ^ ")") andalso
   same_rule @{thm rt2.b} ("grp (H::'a grp) \<Longrightarrow> rt2 G H (" ^ on "H" "x" "y" ^ ")"));
val _ = check "under the bracket"
  (same_rule @{thm rt3.a} ("rt3 (G::'a grp) (" ^ on "G" "x" "y" ^ ")"));
val _ = check "the later of one name"
  (same_rule @{thm rt4.a} ("grp (G::'a grp) \<Longrightarrow> rt4 G (" ^ on "G" "x" "x" ^ ")"));
val _ = check "inductive_set"
  (same_rule @{thm rt5.a} ("grp (G::'a grp) \<Longrightarrow> " ^ on "G" "x" "y" ^ " \<in> rt5 G"));
val _ = check "a binding of the context"
  (same_rule @{thm rt6.a} ("grp (G::'a grp) \<Longrightarrow> rt6 G z (" ^ on "G" "x" "x" ^ ")") andalso
   same_rule @{thm rt6.b} "rt6 (G::'a grp) z z" andalso
   same_rule @{thm rt6.c} ("grp (G::'a grp) \<Longrightarrow> rt6 G z (" ^ on "G" "z" "x" ^ ")"));

(*a direct call reads as the command*)
val ((_, [(_, direct)]), _) =
  Specification.read_multi_specs_abbrevs [(Binding.name "rq", SOME "'a grp \<Rightarrow> 'a \<Rightarrow> bool", NoSyn)]
    [((Binding.empty_atts, "rq G ?p"), ["grp G \<lbrakk>structure\<rbrakk>"], [])] [[(("p", 0), "x \<otimes> y")]] ctxt;
val ((_, [(_, written)]), _) =
  Specification.read_multi_specs [(Binding.name "rq", SOME "'a grp \<Rightarrow> 'a \<Rightarrow> bool", NoSyn)]
    [((Binding.empty_atts, "rq G (x \<otimes> y)"), ["grp G \<lbrakk>structure\<rbrakk>"], [])] ctxt;
val _ = check "Specification.read_multi_specs_abbrevs" (direct aconv written);

(*the parse step, exported: a clause parsed, its binding substituted, nothing checked, a dummy
  left as it is; one proposition of a clause, parsed so and then checked, reads as the text
  written out*)
val [(_, (parsed_concl, [_, parsed_prem]))] =
  Specification.parse_multi_specs_abbrevs [(Binding.name "rq", SOME "'a grp \<Rightarrow> 'a \<Rightarrow> bool", NoSyn)]
    [((Binding.empty_atts, "rq G ?p"), ["grp G \<lbrakk>structure\<rbrakk>", "_ = x"], [])]
    [[(("p", 0), "x \<otimes> y")]] ctxt;
val _ = check "Specification.parse_multi_specs_abbrevs"
  (not (Term.exists_subterm is_Var parsed_concl) andalso
   Term.exists_subterm (fn Free ("x", _) => true | _ => false) parsed_concl andalso
   Term.exists_type (Term.exists_subtype (fn T => T = dummyT)) parsed_concl andalso
   Term.exists_subterm Term.is_dummy_pattern parsed_prem);
val g_ctxt = #2 (Proof_Context.add_fixes [(Binding.name "G", SOME \<^typ>\<open>'a grp\<close>, NoSyn)] ctxt);
val _ = check "Specification.parse_prop_abbrevs"
  (Syntax.check_prop g_ctxt
      (Specification.parse_prop_abbrevs g_ctxt [(("p", 0), "x \<otimes> y")]
        "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> ?p = ?p") aconv
    Syntax.read_prop g_ctxt "grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<otimes> y = x \<otimes> y");

val thy = \<^theory>;
fun error_of text = run thy text;
val head = "inductive rb :: \"'a grp \<Rightarrow> 'a \<Rightarrow> bool\" for G where ";
val _ = check_text "the bindings of one group do not see each other"
  (error_of (head ^ "\"rb G ?q\" if \"grp G\" (structure) abbrevs ?p = \"x\" and ?q = \"?p \<otimes> x\""))
  (SOME "Unbound schematic variable: ?p\nAt command \"inductive\"");
val _ = check_text "a mark in a right-hand side does not reach the next rule"
  (error_of (head ^ "\"rb G x\" if \"?g \<and> True\" abbrevs ?g = \"grp G \<lbrakk>structure\<rbrakk>\" | \"rb G (x \<otimes> x)\""))
  (SOME (no_structure ^ "At command \"inductive\""));
val _ = check_text "a dummy in a right-hand side"
  (error_of (head ^ "\"rb G ?p\" if \"grp G\" (structure) abbrevs ?p = \"_ \<otimes> x\""))
  (SOME "Illegal dummy pattern(s) in term\nAt command \"inductive\"");
val _ =
  [("a second group", "\"rb G ?p\" abbrevs ?p = \"x\" abbrevs ?q = \"x\""),
   ("before for", "\"rb G ?p\" abbrevs ?p = \"x\" for x"),
   ("an empty group", "\"rb G x\" abbrevs"),
   ("(structure) after a right-hand side", "\"rb G ?p\" abbrevs ?p = \"grp G\" (structure)")]
  |> List.app (fn (name, rule) => check name (syntax_error (head ^ rule)));
val _ = check "not for fun"
  (syntax_error "fun rf :: \"nat \<Rightarrow> nat\" where \"rf n = ?p\" abbrevs ?p = \"n\"");
\<close>


section \<open>Structures left unmarked: the judging function of 9.5\<close>

text \<open>A statement is parsed as TAT parses one, by
  \<open>Specification.parse_multi_specs_abbrevs\<close>, and judged in the context of its clause.  Each
  entry is checked whole: its concept, structure term, concept type, premise flag, and the keys of
  each field.\<close>

ML \<open>
val ctxt = \<^context>;
(*a statement parsed as a clause with its own variables: the clause's context, and one field with
  the premises before the conclusion*)
fun parsed_statement ctxt fixes prems concl =
  let
    val vars = map (fn (x, T) => (Binding.name x, SOME T, NoSyn)) fixes;
    val [(clause_ctxt, (c, ps))] =
      Specification.parse_multi_specs_abbrevs [] [((Binding.empty_atts, concl), prems, vars)] [[]]
        ctxt;
  in (clause_ctxt, [("statement", ps @ [c])]) end;
fun unmarked ctxt fixes prems concl =
  uncurry Concept_Notation.unmarked_structures (parsed_statement ctxt fixes prems concl);
fun entries_are name (got: Concept_Notation.unmarked_structure list) expected =
  check (name ^ ", got " ^ \<^make_string> got)
    (length got = length expected andalso
      forall (fn ({concept, structure_term, concept_type, premise, keys}, (c, K, T, p, ks)) =>
          concept = c andalso structure_term aconv K andalso concept_type = T andalso
          premise = p andalso keys = ks)
        (got ~~ expected));
fun free x = Free (x, dummyT);
val a = TFree ("'a", \<^sort>\<open>type\<close>);
val b = TFree ("'b", \<^sort>\<open>type\<close>);
fun concept_typ c T = SOME (Type ("Marks_Test." ^ c, [T]));
val star = [("statement", ["_infix_star"])];
val otimes = [("statement", ["_infix_otimes"])];

val _ = check "Specification.parse_multi_specs_abbrevs: the clause's context types its variables"
  (let val clause_ctxt = #1 (parsed_statement ctxt [("n", "nat")] [] "n = n")
  in fastype_of (Syntax.check_term clause_ctxt (free "n")) = \<^typ>\<open>nat\<close> end);
(*the trial readings prepare the prepared terms again*)
val _ =
  let
    val (clause_ctxt, [(_, ts)]) =
      parsed_statement ctxt [("G", "'a grp"), ("x", "'a")] ["grp G"] "x \<otimes> x = x";
    fun prepare us =
      us |> #2 o Proof_Context.prepare_sorts clause_ctxt
      |> #1 o Type_Infer_Context.prepare_positions clause_ctxt;
    val ts1 = prepare ts;
  in
    check "preparing parsed terms twice changes nothing" (eq_list (op aconv) (prepare ts1, ts1))
  end;

val _ = entries_are "typed operands, which Isabelle refuses"
  (unmarked ctxt [("S", "'a smon"), ("x", "'a"), ("y", "'a")] ["smon S"] "x * y = y * x")
  [("Marks_Test.smon", free "S", concept_typ "smon" a, true, star)];
val _ = entries_are "the same with the index \<^sub>\<emptyset>: not judged"
  (unmarked ctxt [("S", "'a smon"), ("x", "'a"), ("y", "'a")] ["smon S"]
    "x *\<^sub>\<emptyset> y = y *\<^sub>\<emptyset> x")
  [];
val _ = entries_are "untyped operands, which Isabelle reads by times"
  (unmarked ctxt [("S", "'a smon")] ["smon S"] "x * y = y * x")
  [("Marks_Test.smon", free "S", concept_typ "smon" a, true, star)];
val _ = entries_are "nat arithmetic beside a structure: the type of the clause's variable counts"
  (unmarked ctxt [("S", "'a smon"), ("n", "nat")] ["smon S"] "n * n = n") [];
val _ = entries_are "a mixed statement: the first occurrence does not fit, a later one counts"
  (unmarked ctxt [("S", "'a smon"), ("n", "nat"), ("x", "'a"), ("y", "'a")] ["smon S"]
    "n * n = n \<and> x * y = y * x")
  [("Marks_Test.smon", free "S", concept_typ "smon" a, true, star)];
val _ = entries_are "G marked, H unmarked, of one type: the places read as G's"
  (unmarked ctxt [("G", "'a grp"), ("H", "'a grp"), ("x", "'a"), ("y", "'a")]
    ["grp G \<lbrakk>structure\<rbrakk>", "grp H"] "x \<otimes> y = y \<otimes> x")
  [];
val _ = entries_are "G marked, H unmarked, of two types"
  (unmarked ctxt [("G", "'a grp"), ("H", "'b grp"), ("x", "'b"), ("y", "'b")]
    ["grp G \<lbrakk>structure\<rbrakk>", "grp H"] "x \<otimes> y = y \<otimes> x")
  [("Marks_Test.grp", free "H", concept_typ "grp" b, true, otimes)];
val _ = entries_are "both unmarked, of one type: each gets the keys"
  (unmarked ctxt [("G", "'a grp"), ("H", "'a grp"), ("x", "'a"), ("y", "'a")]
    ["grp G", "grp H"] "x \<otimes> y = y \<otimes> x")
  [("Marks_Test.grp", free "G", concept_typ "grp" a, true, otimes),
   ("Marks_Test.grp", free "H", concept_typ "grp" a, true, otimes)];
val _ = entries_are "one concept fact written twice: one entry"
  (unmarked ctxt [("G", "'a grp"), ("x", "'a"), ("y", "'a")] ["grp G", "grp G"]
    "x \<otimes> y = y \<otimes> x")
  [("Marks_Test.grp", free "G", concept_typ "grp" a, true, otimes)];
val _ = entries_are "both unmarked, of two types: each by its own places"
  (unmarked ctxt
    [("G", "'a grp"), ("H", "'b grp"), ("x", "'a"), ("y", "'a"), ("u", "'b"), ("v", "'b")]
    ["grp G", "grp H"] "x \<otimes> y = y \<otimes> x \<and> u \<otimes> v = v \<otimes> u")
  [("Marks_Test.grp", free "G", concept_typ "grp" a, true, otimes),
   ("Marks_Test.grp", free "H", concept_typ "grp" b, true, otimes)];
val _ = entries_are "a name that Isabelle reads as a free variable"
  (unmarked ctxt [("G", "'a grp"), ("x", "'a")] ["grp G"] "x \<in> carrier")
  [("Marks_Test.grp", free "G", concept_typ "grp" a, true, [("statement", ["carrier"])])];
val _ = entries_are "two keys side by side: left before right, here also the order of the text"
  (unmarked ctxt [("G", "'a grp"), ("x", "'a"), ("y", "'a")] ["grp G"] "x \<otimes> y \<in> carrier")
  [("Marks_Test.grp", free "G", concept_typ "grp" a, true,
    [("statement", ["_infix_otimes", "carrier"])])];
(*(x \<otimes> y) \<odot> z*)
val _ = entries_are "two keys in one term: outer before inner, not the order of the text"
  (unmarked ctxt [("G", "'a cgrp"), ("x", "'a"), ("y", "'a"), ("z", "'a")] ["cgrp G"]
    "x \<otimes> y \<odot> z = z")
  [("Marks_Test.cgrp", free "G", concept_typ "cgrp" a, true,
    [("statement", ["_infix_odot", "_infix_otimes"])])];
val _ = entries_are "in a written structure: its keys judged, the subscripted symbol not"
  (unmarked ctxt [("G", "'a grp"), ("F", "'a set \<Rightarrow> 'a grp"), ("x", "'a"), ("y", "'a")]
    ["grp G"] "x \<otimes>\<^bsub>grp (F carrier)\<^esub> y = x")
  [("Marks_Test.grp", free "G", concept_typ "grp" a, true, [("statement", ["carrier"])])];
val _ = entries_are "in the structure term of a mark: not judged"
  (unmarked ctxt [("G", "'a grp"), ("F", "'a set \<Rightarrow> 'a smon")]
    ["grp G", "smon (F carrier) \<lbrakk>structure\<rbrakk>"] "True")
  [];
val _ = entries_are "a bound structure: no premise, its type from its binder"
  (unmarked ctxt [("x", "'a"), ("y", "'a")] []
    "\<forall>G::'a grp. grp G \<longrightarrow> x \<otimes> y = y \<otimes> x")
  [("Marks_Test.grp", free "G", concept_typ "grp" a, false, otimes)];
val _ = entries_are "a bound structure, the key in a written structure under its binder"
  (unmarked ctxt [("F", "'a set \<Rightarrow> 'a grp"), ("x", "'a"), ("y", "'a")] []
    "\<forall>G::'a grp. grp G \<longrightarrow> x \<otimes>\<^bsub>F carrier\<^esub> y = x")
  [("Marks_Test.grp", free "G", concept_typ "grp" a, false, [("statement", ["carrier"])])];
val _ = entries_are "a refinement: its own type"
  (unmarked ctxt [("M", "'a cgrp"), ("x", "'a"), ("y", "'a")] ["cgrp M"] "x \<otimes> y = y \<otimes> x")
  [("Marks_Test.cgrp", free "M", concept_typ "cgrp" a, true, otimes)];
val _ = entries_are "an undeclared structure: no concept type"
  (unmarked ctxt [("x", "'a"), ("y", "'a")] ["grp G"] "x \<otimes> y = y \<otimes> x")
  [("Marks_Test.grp", free "G", NONE, true, otimes)];
val _ = entries_are "the owner marked, a refinement unmarked: only the refinement's own key"
  (unmarked ctxt [("G", "'a grp"), ("x", "'a"), ("y", "'a")]
    ["grp G \<lbrakk>structure\<rbrakk>", "cgrp G"] "x \<otimes> y = x \<odot> y")
  [("Marks_Test.cgrp", free "G", concept_typ "cgrp" a, true, [("statement", ["_infix_odot"])])];
val _ = entries_are "a statement with another error"
  (unmarked ctxt [("S", "'a smon"), ("x", "'a"), ("y", "'a")] ["smon S"]
    "x * y = y * x \<and> Suc True = 0")
  [];
(*the marked statement is expanded again by its reading, which leaves it as it is*)
val _ = entries_are "a premise that is a view written out (5.10)"
  (unmarked ctxt [("G", "'a grp"), ("x", "'a"), ("y", "'a")] ["grp.mon G"]
    "x \<otimes> y = y \<otimes> x")
  [("Marks_Test.mon", Const (\<^const_name>\<open>grp.mon\<close>, dummyT) $ free "G", concept_typ "mon" a,
    true, otimes)];

(*the answers beside the comparison before the single readings (unmarked_judgment_comparison.md
  2): as without it, but at a place that fits only through a coercion; the readings it saves are
  counted in the last section*)
val _ = entries_are "nat at several places beside an unmarked structure"
  (unmarked ctxt [("S", "'a smon"), ("n", "nat")] ["smon S"] "n * n = n * n") [];
val _ = entries_are "G marked, H unmarked, of another type, the places of G's type"
  (unmarked ctxt [("G", "'a grp"), ("H", "'b grp"), ("x", "'a"), ("y", "'a")]
    ["grp G \<lbrakk>structure\<rbrakk>", "grp H"] "x \<otimes> y = y \<otimes> x")
  [];
val _ = entries_are "a place that does not fit beside untyped ones, undecided under the marks"
  (unmarked ctxt [("S", "'a smon"), ("n", "nat")] ["smon S"] "n * n = n \<and> x * y = y * x")
  [("Marks_Test.smon", free "S", concept_typ "smon" a, true, star)];
val _ = entries_are "on int, beside a place on nat: the marks change the reading"
  (unmarked ctxt [("R", "int smon"), ("n", "nat"), ("i", "int"), ("j", "int")] ["smon R"]
    "n * n = n \<and> i * j = j * i")
  [("Marks_Test.smon", free "R", concept_typ "smon" \<^typ>\<open>int\<close>, true, star)];
(*4.7: the mark written first takes x * y*)
val _ = entries_are "before a marked fact of its type, beside a place on nat"
  (unmarked ctxt [("S", "'a smon"), ("T", "'a smon"), ("x", "'a"), ("y", "'a"), ("n", "nat")]
    ["smon T", "smon S \<lbrakk>structure\<rbrakk>"] "x * y = y * x \<and> n * n = n")
  [];
val _ = entries_are "after a marked fact of its type, beside a place on nat"
  (unmarked ctxt [("S", "'a smon"), ("T", "'a smon"), ("x", "'a"), ("y", "'a"), ("n", "nat")]
    ["smon S \<lbrakk>structure\<rbrakk>", "smon T"] "x * y = y * x \<and> n * n = n")
  [];
(*coercions on, with the coercion int*)
val coercing =
  ctxt |> Config.put Subtyping.coercion_enabled true
  |> Context.proof_map (Subtyping.add_coercion \<^term>\<open>int\<close>);
val _ = entries_are "coercions on, a place that fits only through a coercion: not counted"
  (unmarked coercing
    [("S", "'a smon"), ("R", "int smon"), ("n", "nat"), ("m", "nat"), ("x", "'a"), ("y", "'a")]
    ["smon S \<lbrakk>structure\<rbrakk>", "smon R"] "n * m = m * n \<and> x * y = y * x")
  [];
(*known (unmarked_judgment_comparison.md 3): all_fit counts a place that fits through a coercion*)
val _ = entries_are "coercions on, every place fits only through a coercion: counted, by all_fit"
  (unmarked coercing [("R", "int smon"), ("n", "nat"), ("m", "nat")] ["smon R"] "n * m = m * n")
  [("Marks_Test.smon", free "R", concept_typ "smon" \<^typ>\<open>int\<close>, true, star)];

(*the values of an instance are statements of their own (4.6); a value comes with the type of
  its component as a constraint around it*)
val k_ctxt =
  Concept_Notation.separate_terms [1]
    (#2 (Proof_Context.add_fixes [(Binding.name "K", SOME \<^typ>\<open>'a smon\<close>, NoSyn)] ctxt));
val condition = Syntax.parse_prop k_ctxt "smon K";
val value = Syntax.parse_term k_ctxt "\<lambda>x y. x * y";
fun where_value v =
  Concept_Notation.unmarked_structures k_ctxt [("condition", [condition]), ("where", [v])];
val on_K = [("Marks_Test.smon", free "K", concept_typ "smon" a, true, [("where", ["_infix_star"])])];
val _ = entries_are "a where value, its operands untyped" (where_value value) on_K;
val _ = entries_are "a where value at a type that the structure does not give"
  (where_value (Type.constraint \<^typ>\<open>int \<Rightarrow> int \<Rightarrow> int\<close> value)) [];
val _ = entries_are "a where value at the structure's type"
  (where_value (Type.constraint \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> 'a\<close> value)) on_K;
\<close>

context grp
begin
ML \<open>
val _ = entries_are "inside a block, a structure of another type"
  (unmarked \<^context> [("H", "'b grp"), ("x", "'b"), ("y", "'b")] ["grp H"]
    "x \<otimes> y = y \<otimes> x")
  [("Marks_Test.grp", free "H", concept_typ "grp" b, true, otimes)];
val _ = entries_are "inside a block, a structure of the block's type: the places read as the block's"
  (unmarked \<^context> [("H", "'a grp"), ("x", "'a"), ("y", "'a")] ["grp H"]
    "x \<otimes> y = y \<otimes> x")
  [];
\<close>
end

context smon
begin
ML \<open>
val _ = entries_are "inside a block, a second structure of the block's type beside a place on nat"
  (unmarked \<^context> [("T", "'a smon"), ("x", "'a"), ("y", "'a"), ("n", "nat")] ["smon T"]
    "x * y = y * x \<and> n * n = n")
  [];
\<close>
end

text \<open>A name that the table of an instance gives in its context: the instance term reads it there.\<close>

context zgrp
begin
definition smult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" where "smult x y = x"
ML \<open>
val _ = entries_are "a name that the table of the instance gives: read as the instance's"
  (unmarked \<^context> [("S", "'a::zero smon"), ("x", "'a::zero"), ("y", "'a::zero")] ["smon S"]
    "smult x y = x")
  [];
\<close>
end

text \<open>A concept two views below \<open>mon\<close>: its composite name \<open>dgrp.mon\<close> is the chain
  \<open>grp.mon (dgrp.grp D)\<close> (design D 7.3).  A concept fact is quoted from the batch with its
  composite names expanded.\<close>

concept 'a dgrp = "'a grp" + dg :: 'a + assumes dgrp_triv: "True"

ML \<open>
val _ = entries_are "a concept fact in the argument of a composite name"
  (unmarked \<^context> [("G", "'a grp"), ("D", "'a dgrp"), ("x", "'a"), ("y", "'a")]
    ["P (dgrp.mon (if grp G then D else D))"] "x \<otimes> y = y \<otimes> x")
  [("Marks_Test.grp", free "G", concept_typ "grp" a, true, otimes)];
\<close>

text \<open>Two structures of two types, and a name without operands that at the whole of a
  proposition reads as the one or the other, whichever alone is marked (5.10): an entry each, as
  for two of one type (design D 14 item 108).  Each followed reads as its structure's.\<close>

concept 'a wp1 = wp1_c :: "'a set" + assumes wp1_triv: "True"
concept_instance (in wp1) wsub: wp1 where wp1_c = "H" (transparent) for H :: "'a set" by -
concept_instance (in wp1) wsame: wp1 where wp1_c = "wp1.wp1_c \<S>" (transparent) by -

ML \<open>
val wp1s = [("A", "'a wp1"), ("A2", "'b wp1")];
fun on_wp1 x T keys = ("Marks_Test.wp1", free x, concept_typ "wp1" T, true, [("statement", keys)]);
val each = [on_wp1 "A" a ["wsame"], on_wp1 "A2" b ["wsame"]];
val _ = entries_are "two structures of two types, a name that reads as each: an entry each"
  (unmarked \<^context> wp1s [] "wp1 A \<Longrightarrow> wp1 A2 \<Longrightarrow> wsame") each;
val _ = entries_are "the same as the clause of a lemma"
  (unmarked \<^context> wp1s ["wp1 A", "wp1 A2"] "wsame") each;
val _ = entries_are "a name that reads as each, and one that reads as A2's only"
  (unmarked \<^context> wp1s [] "wp1 A \<Longrightarrow> wp1 A2 \<Longrightarrow> wsame \<Longrightarrow> wsub (K :: 'b set)")
  [on_wp1 "A" a ["wsame"], on_wp1 "A2" b ["wsame", "wsub"]];
val _ = entries_are "both marked: no entry"
  (unmarked \<^context> wp1s []
    "wp1 A \<lbrakk>structure\<rbrakk> \<Longrightarrow> wp1 A2 \<lbrakk>structure\<rbrakk> \<Longrightarrow> wsame")
  [];
(*an entry followed: no entry, read as that structure's*)
val wp1_ctxt =
  #2 (Proof_Context.add_fixes
    [(\<^binding>\<open>A\<close>, SOME \<^typ>\<open>'a wp1\<close>, NoSyn), (\<^binding>\<open>A2\<close>, SOME \<^typ>\<open>'b wp1\<close>, NoSyn)]
    \<^context>);
fun followed name s t =
  let
    val got =
      (case Exn.result (Syntax.read_prop wp1_ctxt) s of
        Exn.Res u =>
          if u aconv Syntax.read_prop wp1_ctxt t then NONE else SOME (print wp1_ctxt u)
      | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));
  in
    entries_are (name ^ ": no entry") (unmarked \<^context> wp1s [] s) [];
    check (name ^ ": the reading, got:\n" ^ the_default "" got) (is_none got)
  end;
val _ = followed "A2 marked"
  "wp1 A \<Longrightarrow> wp1 A2 \<lbrakk>structure\<rbrakk> \<Longrightarrow> wsame"
  "wp1 A \<Longrightarrow> wp1 A2 \<Longrightarrow> wp1 (wp1.wsame A2)";
val _ = followed "A marked"
  "wp1 A \<lbrakk>structure\<rbrakk> \<Longrightarrow> wp1 A2 \<Longrightarrow> wsame"
  "wp1 A \<Longrightarrow> wp1 A2 \<Longrightarrow> wp1 (wp1.wsame A)";
val _ = followed "A2's structure written"
  "wp1 A \<Longrightarrow> wp1 A2 \<Longrightarrow> wsame\<^bsub>wp1 A2\<^esub>"
  "wp1 A \<Longrightarrow> wp1 A2 \<Longrightarrow> wp1 (wp1.wsame A2)";
\<close>


section \<open>What Isabelle says of structures left unmarked (9.5, 12.2)\<close>

text \<open>Around the stages of a check in a visible context the batch is judged, and for each
  structure left unmarked its text is said.  At a statement that reads it is a warning, where the
  option concept_unmarked_structure_warning is on; unset, the option is on in interactive mode
  only.  At a statement that the check refuses, the texts follow the message of the error, each
  after a line break, where the option concept_unmarked_structure_hint is on, as it is unset;
  there is no warning.  The commands of a text run from line 1, in interactive mode unless said
  otherwise; the texts are compared word for word.  A check before every other counts the checks
  of batches with a mark: the judgment's trial readings, of which the reading as written only
  where the statement writes a mark; the texts of commands counted here write none, so their own
  checks are not counted.\<close>

ML_file "../thread_messages.ML"

axiomatization smq :: "'a set \<Rightarrow> 'a smon" and gq :: "'a set \<Rightarrow> 'a grp"

ML \<open>
val thy = \<^theory>;
val ctxt = \<^context>;
val S_ctxt =
  #2 (Proof_Context.add_fixes [(\<^binding>\<open>S\<close>, SOME \<^typ>\<open>'a smon\<close>, NoSyn)] ctxt);
(*what the commands of a text give, its positions from line 1, in interactive mode or not: the
  message of its error, and the warnings of 9.5*)
fun said interactive thy text =
  let
    val (failed, ws) =
      Thread_Messages.warnings (fn () =>
        Interactive.setmp interactive (run_from (Position.put_id "0" Position.start) thy) text);
  in (failed, filter (String.isPrefix "The structure ") ws) end;
val warning_off = "declare [[concept_unmarked_structure_warning = false]] ";
val hint_off = "declare [[concept_unmarked_structure_hint = false]] ";
val says_structure = String.isSubstring "The structure ";
(*the message of a command's error with the texts after the message of the check: before the
  last n lines, which the command adds; the last one names the command*)
fun with_texts_before n msg texts =
  let
    val lines = split_lines msg;
    val (checked, added) = chop (length lines - n) lines;
  in cat_lines (checked @ texts @ added) end;
val with_texts = with_texts_before 1;
(*A statement on a theory.  One that reads: the texts are its warnings.  One that is refused: no
  warning, and the texts follow the message that the check has with the option of the error off*)
fun says_in thy name text (refused, expected) =
  let
    val (failed, ws) = said true thy text;
    val plain = if refused then #1 (said true thy (hint_off ^ text)) else NONE;
  in
    check (name ^ ", got:\n" ^ cat_lines (ws @ the_list failed))
      (case (failed, plain) of
        (NONE, NONE) => not refused andalso ws = expected
      | (SOME msg, SOME msg0) =>
          null ws andalso not (says_structure msg0) andalso msg = with_texts msg0 expected
      | _ => false)
  end;
val says = says_in thy;
(*12.2 with one key: the structure s, its concept fact C s as written, on line l, and the key as
  messages quote it, its occurrence that counts on line k; one_key, both on line 1*)
fun one_key_text (at_key, at_fact) s fact key =
  cat_lines
   ["The structure " ^ quote s ^ " does not provide " ^ quote key ^ at_key ^ " here, as " ^
      quote fact ^ at_fact ^ " is not marked as an implicit structure",
    "If " ^ quote s ^ " is meant, please write " ^ quote (fact ^ " \<lbrakk>structure\<rbrakk>") ^
      " or " ^ quote (key ^ "\<^bsub>" ^ fact ^ "\<^esub>")];
fun one_key_at (k, l) =
  let fun line n = " (line " ^ string_of_int n ^ ")" in one_key_text (line k, line l) end;
val one_key = one_key_at (1, 1);
(*of a text without positions*)
val one_key_bare = one_key_text ("", "");
val on_S = one_key "S" "smon S" "*";
val on_G = one_key "G" "grp G" "\<otimes>";
val fix_S = "lemma fixes S :: \"'a smon\" ";
val fix_G = "lemma fixes G :: \"'a grp\" ";
val S_untyped = fix_S ^ "assumes \"smon S\" shows \"x * y = y * x\" oops";
val S_typed = fix_S ^ "and x y :: 'a assumes \"smon S\" shows \"x * y = y * x\" oops";
val G_typed = fix_G ^ "and x y :: 'a assumes \"grp G\" shows \"x \<otimes> y = y \<otimes> x\" oops";

val _ = says "typed operands: Isabelle's error, then the text" S_typed (true, [on_S]);
val _ = says "untyped operands: the warning, the statement read by times" S_untyped (false, [on_S]);
(*the whole message: Isabelle's ends with a line break of its own*)
val _ =
  let val (failed, ws) = said true thy S_typed in
    check ("refused by type inference: the whole message, got:\n" ^
        cat_lines (ws @ the_list failed))
      (null ws andalso failed = SOME (cat_lines
        ["Type unification failed: Variable 'a::type not of sort times", "",
         "Type error in application: incompatible operand type", "",
         "Operator:  (*) :: ??'a \<Rightarrow> ??'a \<Rightarrow> ??'a", "Operand:   x :: 'a", "",
         on_S, "At command \"lemma\" (line 1)"]))
  end;
val _ =
  let val (failed, ws) = said true thy G_typed in
    check ("refused by zone D: the whole message, got:\n" ^ cat_lines (ws @ the_list failed))
      (null ws andalso failed = SOME (cat_lines
        ["Notation \"\<otimes>\" (line 1) cannot be resolved: no implicit structure here provides it",
         "Please write \"\<otimes>\<^bsub>the structure\<^esub>\" to say which structure is meant",
         on_G, "At command \"lemma\" (line 1)"]))
  end;
val _ = says "a name that Isabelle reads as a free variable"
  (fix_G ^ "and x :: 'a assumes \"grp G\" shows \"x \<in> carrier\" oops")
  (false, [one_key "G" "grp G" "carrier"]);
val _ = says "nat arithmetic beside a structure: nothing"
  (fix_S ^ "and n :: nat assumes \"smon S\" shows \"n * n = n\" oops") (false, []);
val _ = says "G marked, H unmarked, of one type: nothing"
  ("lemma fixes G H :: \"'a grp\" and x y :: 'a " ^
    "assumes \"grp G \<lbrakk>structure\<rbrakk>\" and \"grp H\" shows \"x \<otimes> y = y \<otimes> x\" oops")
  (false, []);
val _ = says "G marked, H unmarked, of two types: H's text"
  (fix_G ^ "and H :: \"'b grp\" and x y :: 'b " ^
    "assumes \"grp G \<lbrakk>structure\<rbrakk>\" and \"grp H\" shows \"x \<otimes> y = y \<otimes> x\" oops")
  (true, [one_key "H" "grp H" "\<otimes>"]);
val _ = says "both unmarked, of two types: two texts, in the order of the text"
  (fix_G ^ "and H :: \"'b grp\" and x y :: 'a and u v :: 'b assumes \"grp G\" and \"grp H\" " ^
    "shows \"x \<otimes> y = y \<otimes> x \<and> u \<otimes> v = v \<otimes> u\" oops")
  (true, [on_G, one_key "H" "grp H" "\<otimes>"]);
val _ = says "the conclusion before its if: the order of the text, not of the batch"
  ("lemma \"grp G \<Longrightarrow> x \<otimes> y = y \<otimes> x\" if \"grp H\" and \"u \<otimes> v = v \<otimes> u\" " ^
    "for G :: \"'a grp\" and H :: \"'b grp\" and x y :: 'a and u v :: 'b oops")
  (true, [on_G, one_key "H" "grp H" "\<otimes>"]);
val _ = says "a bound structure"
  ("lemma fixes x y :: 'a shows \"\<forall>G::'a grp. grp G \<longrightarrow> x \<otimes> y = y \<otimes> x\" oops")
  (true, [on_G]);
val _ = says "inside a block, a structure of the block's type: nothing"
  ("context grp begin lemma fixes H :: \"'a grp\" and x y :: 'a assumes \"grp H\" " ^
    "shows \"x \<otimes> y = y \<otimes> x\" oops end")
  (false, []);
val _ = says "two keys"
  (fix_G ^ "and x y :: 'a assumes \"grp G\" shows \"x \<otimes> y \<in> carrier\" oops")
  (true,
   [cat_lines
     ["The structure \"G\" does not provide \"\<otimes>\" (line 1) and \"carrier\" (line 1) here, " ^
        "as \"grp G\" (line 1) is not marked as an implicit structure",
      "If \"G\" is meant, please write \"grp G \<lbrakk>structure\<rbrakk>\", " ^
        "or \"\<otimes>\<^bsub>grp G\<^esub>\" and \"carrier\<^bsub>grp G\<^esub>\""]]);
val _ = says "three keys"
  ("lemma fixes G :: \"'a cgrp\" and x y z :: 'a assumes \"cgrp G\" " ^
    "shows \"x \<odot> y \<otimes> z \<in> carrier\" oops")
  (true,
   [cat_lines
     ["The structure \"G\" does not provide \"\<odot>\" (line 1), \"\<otimes>\" (line 1) and " ^
        "\"carrier\" (line 1) here, as \"cgrp G\" (line 1) is not marked as an implicit structure",
      "If \"G\" is meant, please write \"cgrp G \<lbrakk>structure\<rbrakk>\", or " ^
        "\"\<odot>\<^bsub>cgrp G\<^esub>\", \"\<otimes>\<^bsub>cgrp G\<^esub>\" and " ^
        "\"carrier\<^bsub>cgrp G\<^esub>\""]]);
(*5.10: the fact quoted as written, e; the subscript C e, printed with the view hidden*)
val _ = says "a concept fact that is a view written out (5.10)"
  (fix_G ^ "and x y :: 'a assumes \"grp.mon G\" shows \"x \<otimes> y = y \<otimes> x\" oops")
  (true,
   [cat_lines
     ["The structure \"grp.mon G\" does not provide \"\<otimes>\" (line 1) here, " ^
        "as \"grp.mon G\" (line 1) is not marked as an implicit structure",
      "If \"grp.mon G\" is meant, please write \"grp.mon G \<lbrakk>structure\<rbrakk>\" or " ^
        "\"\<otimes>\<^bsub>mon G\<^esub>\""]]);
(*structures of two types, a name without operands that reads as each alone (5.10, design D 14
  item 108)*)
val _ = says "two structures of two types, a name that reads as each: a warning each"
  ("lemma fixes A :: \"'a wp1\" and A2 :: \"'b wp1\" " ^
    "shows \"wp1 A \<Longrightarrow> wp1 A2 \<Longrightarrow> wsame\" oops")
  (false, [one_key "A" "wp1 A" "wsame", one_key "A2" "wp1 A2" "wsame"]);
val A_marked =
  message (fn () => Syntax.read_prop wp1_ctxt
    "wp1 A \<lbrakk>structure\<rbrakk> \<Longrightarrow> wp1 A2 \<Longrightarrow> wsame \<Longrightarrow> wsub (K :: 'b set)");
val _ =
  check ("the one of the other type marked: Isabelle's error, then the text of A2, got:\n" ^
      A_marked)
    (A_marked = cat_lines
      ["Type unification failed", "",
       "Type error in application: incompatible operand type", "",
       "Operator:  wsub :: 'a set \<Rightarrow> 'a wp1", "Operand:   K :: 'b set", "",
       one_key_bare "A2" "wp1 A2" "wsub"]);
val both_marked =
  message (fn () => Syntax.read_prop wp1_ctxt
    "wp1 A \<lbrakk>structure\<rbrakk> \<Longrightarrow> wp1 A2 \<lbrakk>structure\<rbrakk> \<Longrightarrow> wsame");
val _ =
  check ("both marked: the ambiguity of 5.10, got:\n" ^ both_marked)
    (both_marked = cat_lines
      ["Ambiguous name \"wsame\"",
       "Candidates:",
       "  wp1 (wp1.wsame A)   : bool    (from \"wp1 A\")",
       "  wp1 (wp1.wsame A2)  : bool    (from \"wp1 A2\")",
       "Please write one of the above terms"]);

(*positions on several lines: the key's is that of its first occurrence in the text that
  counts, the fact's where it is written*)
val _ = says "the fact on line 1, the occurrence that counts on line 3"
  (fix_S ^ "and n :: nat and x y :: 'a assumes \"smon S\"\n  shows \"n * n = n \<and>\n" ^
    "    x * y = y * x\" oops")
  (true,
   [cat_lines
     ["The structure \"S\" does not provide \"*\" (line 3) here, as \"smon S\" (line 1) is not " ^
        "marked as an implicit structure",
      "If \"S\" is meant, please write \"smon S \<lbrakk>structure\<rbrakk>\" or " ^
        "\"*\<^bsub>smon S\<^esub>\""]]);
(*the walk meets the second * first*)
val _ = says "the occurrence first in the text, not first in the walk"
  (fix_S ^ "and x y z :: 'a assumes \"smon S\" shows \"x * y\n  * z = z\" oops") (true, [on_S]);

(*the keys in the order of the text, the second line too; the entry's are outer before inner,
  premises first*)
val _ = says "two keys, the inner one first in the text"
  ("lemma fixes G :: \"'a cgrp\" and x y z :: 'a assumes \"cgrp G\" " ^
    "shows \"x \<otimes> y\n  \<odot> z = z\" oops")
  (true,
   [cat_lines
     ["The structure \"G\" does not provide \"\<otimes>\" (line 1) and \"\<odot>\" (line 2) here, " ^
        "as \"cgrp G\" (line 1) is not marked as an implicit structure",
      "If \"G\" is meant, please write \"cgrp G \<lbrakk>structure\<rbrakk>\", " ^
        "or \"\<otimes>\<^bsub>cgrp G\<^esub>\" and \"\<odot>\<^bsub>cgrp G\<^esub>\""]]);
val _ = says "the conclusion before its if: its key first"
  ("lemma \"x \<otimes> y = y \<otimes> x\"\n  if \"grp G\" and \"u \<in> carrier\" " ^
    "for G :: \"'a grp\" and x y u :: 'a oops")
  (true,
   [cat_lines
     ["The structure \"G\" does not provide \"\<otimes>\" (line 1) and \"carrier\" (line 2) here, " ^
        "as \"grp G\" (line 2) is not marked as an implicit structure",
      "If \"G\" is meant, please write \"grp G \<lbrakk>structure\<rbrakk>\", " ^
        "or \"\<otimes>\<^bsub>grp G\<^esub>\" and \"carrier\<^bsub>grp G\<^esub>\""]]);

(*a concept fact in the argument of a composite name, quoted from the batch with the name
  expanded*)
val _ = says "a concept fact in the argument of a composite name"
  (fix_G ^ "and D :: \"'a dgrp\" and x y :: 'a assumes \"P (dgrp.mon (if\n" ^
    "  grp G then D else D))\"\n  shows \"x \<otimes> y = y \<otimes> x\" oops")
  (true, [one_key_at (3, 2) "G" "grp G" "\<otimes>"]);
(*the path of grp G, followed in the batch before the expansion, reaches grp H; H, of another
  type, has no entry, so nothing else is quoted*)
val _ = says "two concept facts in the argument of a composite name: G's quotes its own"
  ("lemma fixes G :: \"'a grp\" and H :: \"'b grp\" and D :: \"'a dgrp\" and x y :: 'a " ^
    "assumes \"P (dgrp.mon (if grp G then D else if b then D else\n" ^
    "  if grp H then D else D))\"\n  shows \"x \<otimes> y = y \<otimes> x\" oops")
  (true, [one_key_at (3, 1) "G" "grp G" "\<otimes>"]);
(*design D 14 item 63: the fact quoted as its chain of views, as the subscript; the structure
  printed alone, its inner view hidden*)
val _ = says "a concept fact that writes a composite name: quoted as its chain of views"
  ("lemma fixes D :: \"'a dgrp\" and x y :: 'a assumes \"mon (dgrp.mon D)\" " ^
    "shows \"x \<otimes> y = y \<otimes> x\" oops")
  (true, [one_key "grp.mon D" "mon D" "\<otimes>"]);

(*the checks of commands other than lemma*)
val header =
  "concept 'a uw2 = uN :: \"'a set\" + ua :: 'a + assumes h: \"smon (smq uN) \<Longrightarrow> ua * ua = ua\"";
val _ = says "a proposition of a header: on a structure that is no variable" header
  (true, [one_key "smq uN" "smon (smq uN)" "*"]);
val _ = says "an assumption of a header that is wholly a concept fact: nothing"
  ("concept 'a uw1 = uN :: \"'a set\" + ua :: 'a + assumes q: \"smon (smq uN)\" and " ^
    "e: \"ua * ua = ua\"")
  (false, []);
val _ = says "a clause of inductive"
  "inductive ui :: \"'a \<Rightarrow> bool\" for S :: \"'a smon\" where \"smon S \<Longrightarrow> ui (x * y)\""
  (true, [on_S]);
val _ = says "a value of concept_instance"
  "concept_instance ci: \"'a smon\" where smult = \"\<lambda>(x::'a) y. x * y\" if k: \"smon K\" for K"
  (true, [one_key "K" "smon K" "*"]);
val _ = says "a statement of have"
  "notepad begin fix S :: \"'a smon\" and x y :: 'a have \"smon S \<Longrightarrow> x * y = y * x\""
  (true, [on_S]);
(*typedef adds a line to the error of its check (cat_error)*)
val _ =
  let
    val text =
      "typedef 'a ut = \"{x::'a. \<forall>S::'a smon. smon S \<longrightarrow> x * x = x}\"";
    val (failed, ws) = said true thy text;
    val plain = the (#1 (said true thy (hint_off ^ text)));
  in
    check ("the lines that a command adds to the error come after the texts, got:\n" ^
        cat_lines (ws @ the_list failed) ^ "\nwithout:\n" ^ plain)
      (null ws andalso
        String.isPrefix "The error(s) above occurred" (nth (rev (split_lines plain)) 1) andalso
        failed = SOME (with_texts_before 2 plain [on_S]))
  end;
(*A proposition that its check reads, by times at a type of its own, and that the package then
  refuses for that type: the warning from the check, and the texts after the package's message,
  without positions as the judgment is made outside a check (hint_on_error.md 11)*)
val _ =
  let
    fun header_of name prop =
      "concept 'a " ^ name ^ " = uN :: \"'a set\" + assumes h: \"" ^ prop ^ "\"";
    val warned = one_key "smq uN" "smon (smq uN)" "*";
    val text = one_key_bare "smq uN" "smon (smq uN)" "*";
    fun refused name decl expected_start =
      let
        val got = said true thy decl;
        val got_tat = said true thy (warning_off ^ decl);
        val got_off = said true thy (hint_off ^ decl);
        fun show (failed, ws) = cat_lines (ws @ the_list failed);
      in
        check (name ^ ", got:\n" ^ show got ^ "\nwarning off:\n" ^ show got_tat ^
            "\nhint off:\n" ^ show got_off)
          (case (got, got_tat, got_off) of
            ((SOME msg, ws), (SOME msg_tat, []), (SOME msg0, ws0)) =>
              ws = [warned] andalso ws0 = [warned] andalso
              String.isPrefix expected_start msg0 andalso not (says_structure msg0) andalso
              msg = with_texts msg0 [text] andalso msg_tat = msg
          | _ => false)
      end;
    fun unchanged name decl =
      let val (got, got_off) = (said true thy decl, said true thy (hint_off ^ decl)) in
        check (name ^ ", got:\n" ^ cat_lines (#2 got @ the_list (#1 got)))
          (is_some (#1 got) andalso null (#2 got) andalso got = got_off)
      end;
  in
    refused "a proposition that reads and whose type the package cannot determine"
      (header_of "uw3" "smon (smq uN) \<Longrightarrow> x * y = y * x")
      "The assumption \"h\" (line 1) needs a type annotation on the term \"x\"";
    refused "a proposition that reads and has an extra type variable"
      (header_of "uw4" "smon (smq uN) \<Longrightarrow> x * y = y * x \<and> (z::'b) = z")
      "Extra type variable 'b in concept \"uw4\"";
    refused ("two propositions of one clause, refused at the one whose type the package cannot " ^
        "determine: its text")
      ("concept 'a uw7 = uN :: \"'a set\" + assumes h2: \"(z::'a) = z\" and" ^
        " h: \"smon (smq uN) \<Longrightarrow> x * y = y * x\"")
      "The assumption \"h\" (line 1) needs a type annotation on the term \"x\"";
    unchanged "a proposition without a key that the package refuses: its message as it is"
      (header_of "uw5" "x = x");
    (*judged in full: the fact is marked*)
    unchanged "a proposition that the package refuses with nothing unmarked: its message as it is"
      (header_of "uw6"
        "smon (smq uN) \<lbrakk>structure\<rbrakk> \<Longrightarrow> x * y = y * x \<and> z = z")
  end;

(*read in ML, without positions*)
val S_typed_props = ["smon S", "(x::'a) * y = y * x"];
val _ =
  let
    val text =
      cat_lines
       ["The structure \"S\" does not provide \"*\" here, as \"smon S\" is not marked as an " ^
          "implicit structure",
        "If \"S\" is meant, please write \"smon S \<lbrakk>structure\<rbrakk>\" or " ^
          "\"*\<^bsub>smon S\<^esub>\""];
    fun refused ctxt' = message (fn () => Syntax.read_props ctxt' S_typed_props);
    val plain = refused (Config.put Concept_Notation.unmarked_structure_hint false S_ctxt);
  in
    check "a refused text without positions: the text without them"
      (not (says_structure plain) andalso refused S_ctxt = cat_lines [plain, text]);
    check "a refused text in a context that is not visible: the error as it is"
      (refused (Context_Position.set_visible false S_ctxt) = plain);
    check "the error of a refused check is an ERROR with the text"
      (not (can (Syntax.read_props S_ctxt) S_typed_props) andalso
        ((Syntax.read_props S_ctxt S_typed_props; false) handle ERROR msg => says_structure msg))
  end;
val _ =
  let
    fun warnings_of ctxt' =
      #2 (Thread_Messages.warnings (fn () =>
        Interactive.setmp true (Syntax.read_props ctxt') ["smon S", "x * y = y * x"]))
      |> filter (String.isPrefix "The structure ");
  in
    check "a visible context, a text without positions: the warning without them"
      (warnings_of S_ctxt =
        [cat_lines
          ["The structure \"S\" does not provide \"*\" here, as \"smon S\" is not marked as an " ^
            "implicit structure",
           "If \"S\" is meant, please write \"smon S \<lbrakk>structure\<rbrakk>\" or " ^
            "\"*\<^bsub>smon S\<^esub>\""]]);
    check "a context that is not visible: nothing"
      (null (warnings_of (Context_Position.set_visible false S_ctxt)))
  end;
(*the keys in the order of the entry, as sort is stable*)
val _ =
  let
    val G_ctxt =
      #2 (Proof_Context.add_fixes
        (map (fn (x, T) => (Binding.name x, SOME T, NoSyn))
          [("G", \<^typ>\<open>'a cgrp\<close>), ("x", \<^typ>\<open>'a\<close>), ("y", \<^typ>\<open>'a\<close>),
           ("z", \<^typ>\<open>'a\<close>)])
        ctxt);
    val msg = message (fn () => Syntax.read_props G_ctxt ["cgrp G", "x \<otimes> y \<odot> z = z"]);
  in
    check ("a text without positions: the keys in the order of the entry, got:\n" ^ msg)
      (String.isSuffix
        (cat_lines
          ["", "The structure \"G\" does not provide \"\<odot>\" and \"\<otimes>\" here, as " ^
            "\"cgrp G\" is not marked as an implicit structure",
           "If \"G\" is meant, please write \"cgrp G \<lbrakk>structure\<rbrakk>\", or " ^
            "\"\<odot>\<^bsub>cgrp G\<^esub>\" and \"\<otimes>\<^bsub>cgrp G\<^esub>\""]) msg)
  end;

(*the option of the warning (unmarked_hint_cost.md 11)*)
val warning_on = "declare [[concept_unmarked_structure_warning]] ";
val _ = check "the warning's option unset in a batch build: nothing"
  (said false thy S_untyped = (NONE, []));
val _ = check "the warning's option set in a batch build: the warning"
  (said false thy (warning_on ^ S_untyped) = (NONE, [on_S]));
val _ = check "the warning's option unset in interactive mode: the warning"
  (said true thy S_untyped = (NONE, [on_S]));
val _ = check "the warning's option false in interactive mode: nothing"
  (said true thy (warning_off ^ S_untyped) = (NONE, []));

(*the option of the error: on unless set, in a batch build too; each option governs its own
  message (hint_on_error.md 3)*)
val S_refused = the (#1 (said true thy (hint_off ^ S_typed)));
val with_text = (SOME (with_texts S_refused [on_S]), []: string list);
val _ = check "the error's option unset in a batch build: the text on the error"
  (said false thy S_typed = with_text);
val _ = check "the warning's option false, the error's unset: the text on the error"
  (said true thy (warning_off ^ S_typed) = with_text);
val _ = check "the error's option false, the warning's on: the error as it is, no warning"
  (said true thy (warning_on ^ hint_off ^ S_typed) = (SOME S_refused, []));
val _ = check "both options false: the error as it is; a statement that reads, nothing"
  (said true thy (warning_off ^ hint_off ^ S_typed) = (SOME S_refused, []) andalso
    said true thy (warning_off ^ hint_off ^ S_untyped) = (NONE, []));
val _ = check "the warning's option false: the text on the error of a header's proposition"
  (case (said true thy (warning_off ^ header), said true thy (warning_off ^ hint_off ^ header)) of
    ((SOME msg, []), (SOME msg0, [])) =>
      msg = with_texts msg0 [one_key "smq uN" "smon (smq uN)" "*"]
  | _ => false);

(*the batch as a check hands it to its stages, with the position types appended
  (Syntax_Phases.check_terms_marks): the judgment in the check prepares it again*)
val _ =
  let
    val (clause_ctxt, [(_, ts)]) =
      parsed_statement ctxt [("G", "'a grp"), ("x", "'a")] ["grp G"] "x \<otimes> x = x";
    fun prepare us =
      us |> #2 o Proof_Context.prepare_sorts clause_ctxt
      |> Type_Infer_Context.prepare_positions clause_ctxt;
    val (ts1, ps) = prepare ts;
    val batch = ts1 @ map (Logic.mk_type o #2) ps;
    val (batch', ps') = prepare batch;
  in
    check "preparing the batch of a check again changes nothing"
      (not (null ps) andalso eq_list (op aconv) (batch', batch) andalso null ps')
  end;

(*the trial readings, and the number of statements of each (the position types that a check
  appends not counted), the last first*)
val trials = Unsynchronized.ref 0;
val trial_terms = Unsynchronized.ref ([]: int list);
val count_trials =
  Syntax_Phases.term_check' ~1000 "count_trials" (fn ts => fn _ =>
    (if exists (Term.exists_Const (fn (c, _) => c = Proof_Context.implicit_structureN)) ts
     then
      (Unsynchronized.change trials (fn n => n + 1);
       Unsynchronized.change trial_terms
         (cons (length (filter_out (can Logic.dest_type) ts))))
     else ();
     NONE));
fun trials_of interactive text =
  let
    val _ = trials := 0;
    val _ = said interactive (Context.theory_map count_trials thy) text;
  in ! trials end;
val _ = check "the warning's option unset in a batch build: no trial reading"
  (trials_of false S_untyped = 0 andalso trials_of false (warning_on ^ S_untyped) > 0);
val _ = check "the warning's option false in interactive mode: no trial reading"
  (trials_of true (warning_off ^ S_untyped) = 0 andalso trials_of true S_untyped > 0);
val _ = check "the error's option false: no trial reading at a refused statement"
  (trials_of true (hint_off ^ S_typed) = 0 andalso trials_of false S_typed > 0);
(*a statement parsed as above, judged: its entries and the trial readings*)
fun judged fixes prems concl =
  let
    val (clause_ctxt, fields) =
      parsed_statement (Context.proof_map count_trials ctxt) fixes prems concl;
    val _ = trials := 0;
    val entries = Concept_Notation.unmarked_structures clause_ctxt fields;
  in (entries, ! trials) end;
val _ = check "a concept fact with one candidate that does not fit: no entry, one trial reading"
  (case judged [("S", "'a smon"), ("n", "nat")] ["smon S"] "n * n = n" of
    ([], 1) => true
  | _ => false);
(*all_fit and the statement marked; the reading as written has no mark*)
val _ = check "two candidates that do not fit: no entry, no single reading"
  (case judged [("S", "'a smon"), ("n", "nat")] ["smon S"] "n * n = n * n" of
    ([], 2) => true
  | _ => false);
(*all three readings carry G's mark; four without the comparison*)
val _ = check "G marked, H unmarked, of another type: no entry, no single reading"
  (case judged [("G", "'a grp"), ("H", "'b grp"), ("x", "'a"), ("y", "'a")]
      ["grp G \<lbrakk>structure\<rbrakk>", "grp H"] "x \<otimes> y = y \<otimes> x" of
    ([], 3) => true
  | _ => false);

(*Syntax_Phases.parse_term checks each parse tree in a context that is not visible: the reports
  come from the command's check of the tree that is left (design D 9.1; of two trees in the last
  section)*)
fun reports_of ctxt text =
  #2 (Thread_Messages.reports (fn () =>
    Options.strict_thread_update [Options.spec "pide_reports" "true"]
      (Print_Mode.setmp [Print_Mode.PIDE] (Syntax.read_prop ctxt))
      (Syntax.implode_input
        (Input.source true text (Position.put_id "0" Position.start, Position.none)))));
fun reported ctxt name text =
  let val rs = reports_of ctxt text in
    check (name ^ ": the typing reported") (exists (String.isSubstring Markup.typingN) rs);
    check (name ^ ": the operation that a symbol reads as reported")
      (exists (String.isSubstring "smon.smult") rs)
  end;
val _ =
  reported S_ctxt "one parse tree" "smon S \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) * y = y * x";
\<close>

text \<open>Where each term of the batch is a statement of its own (\<open>Proof_Context.separate_statements\<close>:
  the clauses of a command, the propositions of a header's clause, the right-hand sides of an
  \<open>abbrevs\<close> group), each is judged alone first: its trial readings read that term only.  Where
  no statement gets an entry, nothing is said.  Where some do and the batch has several statements,
  the batch is read once more, every unmarked concept fact marked and every occurrence that an entry
  reports written with the structure of its fact; the entries stand where it reads, and nothing is
  said for them where it does not.  A statement with several entries has them in several such
  readings, the first entry of every statement in the first (design D 14 item 113).\<close>

ML \<open>
(*the trial readings of a text in interactive mode: the statements of each, in order*)
fun trials_are name text expected =
  let
    val _ = trial_terms := [];
    val _ = trials_of true text;
    val got = rev (! trial_terms);
  in
    check (name ^ ", the statements of each trial reading, got: " ^ commas (map string_of_int got))
      (got = expected)
  end;
(*n trial readings, each of one statement*)
fun trials_of_one_term name text n = trials_are name text (replicate n 1);

(*one clause a line*)
val forgotten3 =
  "inductive ur :: \"'a::times smon \<Rightarrow> 'a \<Rightarrow> bool\" where \"smon S \<Longrightarrow> ur S (x * y)\"\n" ^
  "  | \"smon S \<Longrightarrow> ur S (x * x)\"\n" ^
  "  | \"smon S \<Longrightarrow> ur S (y * y)\"";
val _ = says "three clauses, the mark forgotten in each: a warning each, on the lines of its clause"
  forgotten3 (false, map (fn l => one_key_at (l, l) "S" "smon S" "*") [1, 2, 3]);
(*one all_fit reading a clause, then the batch once*)
val _ = trials_are "three clauses, the mark forgotten in each" forgotten3 [1, 1, 1, 3];
(*the right-hand sides of one abbrevs group, each a statement of its own (9.1)*)
val _ = trials_are "an abbrevs group, the mark forgotten in each right-hand side"
  ("lemma fixes S :: \"'a::times smon\" and x y :: 'a abbrevs ?u = \"smon S \<longrightarrow> x * y = x\"" ^
    " and ?v = \"smon S \<longrightarrow> y * y = y\" shows True oops") [1, 1, 2];

val silent3 =
  "inductive un :: \"'a smon \<Rightarrow> nat \<Rightarrow> bool\" where \"smon S \<Longrightarrow> un S (n * n)\"\n" ^
  "  | \"smon S \<Longrightarrow> un S (m * m)\"\n" ^
  "  | \"smon S \<Longrightarrow> un S (k * k)\"";
val _ = says "three clauses, nat arithmetic beside an unmarked structure in each: nothing"
  silent3 (false, []);
(*one all_fit reading a clause, which fails*)
val _ = trials_of_one_term "three clauses, nat arithmetic beside an unmarked structure" silent3 3;

val bound3 =
  "concept 'a uh = \"'a smon\" + assumes\n" ^
  "  b1: \"\<forall>T :: 'a smon. smon T \<longrightarrow> (x1 :: 'a) * y1 = y1 * x1\" and\n" ^
  "  b2: \"\<forall>T :: 'a smon. smon T \<longrightarrow> (x2 :: 'a) * y2 = y2 * x2\" and\n" ^
  "  b3: \"\<forall>T :: 'a smon. smon T \<longrightarrow> (x3 :: 'a) * y3 = y3 * x3\"";
val _ = says "a header's clause of three propositions, each a structure under a binder: nothing"
  bound3 (false, []);
(*an assumption: all_fit, then the header's structure reads every place*)
val _ = trials_of_one_term "a header's clause of three propositions" bound3 6;

(*the other clause refused by type inference: the batch does not read*)
val _ = says "a clause beside one with another error: nothing on the error"
  ("inductive ue :: \"'a::times smon \<Rightarrow> 'a \<Rightarrow> bool\" where " ^
    "\"smon S \<Longrightarrow> ue S (x * y)\" | \"ue S True\"")
  (true, []);

(*design D 14 item 113: in the batch the first clause makes the argument of up a nat; alone, the
  second leaves its type open, and n * n reads as the unmarked structure's, or in the block as the
  block's.  The batch read once more decides an entry of the second*)
val up_S =
  " for S :: \"'a smon\" where \"up S (Suc 0)\" | \"smon S \<Longrightarrow> up S n \<Longrightarrow> up S (n * n)\"";
val _ = says "a type that only another clause gives: the batch read again, nothing"
  ("inductive up" ^ up_S) (false, []);
(*the second clause alone, then the batch, which does not read*)
val _ = trials_are "a type that only another clause gives" ("inductive up" ^ up_S) [1, 2];
val up_typed = "inductive up :: \"'a smon \<Rightarrow> nat \<Rightarrow> bool\"" ^ up_S;
val _ = says "the same, the predicate's type written: nothing" up_typed (false, []);
(*no entry: the batch is not read*)
val _ = trials_are "the same, the predicate's type written" up_typed [1];
(*partly written: its "_" leaves the type to the batch, as with no type written*)
val up_partly = "inductive up :: \"'a smon \<Rightarrow> _ \<Rightarrow> bool\"" ^ up_S;
val _ = says "the same, the predicate's type partly written: nothing" up_partly (false, []);
val _ = trials_are "the same, the predicate's type partly written" up_partly [1, 2];
val up_T =
  "inductive up for T :: \"nat smon\" where \"up T (Suc 0)\" | \"smon T \<Longrightarrow> up T n \<Longrightarrow> up T (n * n)\"";
val up_T_in_block = "context smon begin " ^ up_T ^ " end";
val _ = says "inside a block, a type that only another clause gives: not seen, nothing"
  up_T_in_block (false, []);
(*judged alone, nothing found: not read again*)
val _ = trials_are "inside a block, a type that only another clause gives" up_T_in_block [1, 1];
val _ = says "the same outside the block: the warning" up_T (false, [one_key "T" "smon T" "*"]);
(*the batch read once more confirms it*)
val _ = trials_are "the same outside the block" up_T [1, 2];

(*forgotten3 without the type of ur*)
val forgotten3_untyped =
  "inductive ur where \"smon S \<Longrightarrow> ur S (x * y)\"\n" ^
  "  | \"smon S \<Longrightarrow> ur S (x * x)\"\n" ^
  "  | \"smon S \<Longrightarrow> ur S (y * y)\"";
(*what 45f662f gives: the three texts of forgotten3*)
val _ = says "three clauses, the predicate's type not written, the mark forgotten in each"
  forgotten3_untyped (false, map (fn l => one_key_at (l, l) "S" "smon S" "*") [1, 2, 3]);
(*each clause alone, then the batch once*)
val _ =
  trials_are "three clauses, the predicate's type not written" forgotten3_untyped [1, 1, 1, 3];
val forgotten1_untyped = "inductive ur where \"smon S \<Longrightarrow> ur S (x * y)\"";
val _ = says "one clause, the predicate's type not written, the mark forgotten: the warning"
  forgotten1_untyped (false, [on_S]);
(*a batch of one statement is not read again*)
val _ = trials_are "one clause, the predicate's type not written" forgotten1_untyped [1];

(*In the batch the first clause makes the bracket's structure a nat grp, so x * y is nat's and
  does not fit S; alone, the second clause leaves the bracket's type open and x * y fits S.  The
  bracket is one mark for the batch, which does not read*)
val bracket2 =
  "inductive rb :: \"'a smon \<Rightarrow> nat \<Rightarrow> bool\" for S :: \"'a smon\" where " ^
  "(structure \"gq UNIV\" :: \"_ grp\") \"rb S (n \<otimes> m)\"\n" ^
  "  | \"smon S \<Longrightarrow> x \<otimes> y = y \<otimes> x \<Longrightarrow> x * y = y * x \<Longrightarrow> rb S 0\"";
val _ = says "a type that only the bracket's mark in another clause gives: nothing" bracket2
  (false, []);
(*the second clause alone, then the batch*)
val _ = trials_are "a type that only the bracket's mark in another clause gives" bracket2 [1, 2];

(*two entries in one clause, of one type, report one occurrence: the batch read twice*)
val u2 =
  "inductive u2 :: \"'a::times smon \<Rightarrow> 'a smon \<Rightarrow> 'a \<Rightarrow> bool\" where " ^
  "\"smon S \<Longrightarrow> smon R \<Longrightarrow> u2 S R (x * y)\"\n" ^
  "  | \"smon S \<Longrightarrow> u2 S S (x * x)\"";
(*as 45f662f: S's and R's texts on line 1, then S's on line 2*)
val _ = says "two entries in one clause" u2
  (false,
   [one_key_at (1, 1) "S" "smon S" "*", one_key_at (1, 1) "R" "smon R" "*",
    one_key_at (2, 2) "S" "smon S" "*"]);
val _ = trials_are "two entries in one clause" u2 [1, 1, 1, 2, 2];

(*only the occurrences reported are written: n * n written as S's would not read*)
val um =
  "inductive um :: \"'a::times smon \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> bool\" where " ^
  "\"smon S \<Longrightarrow> um S (x * y) (n * n)\"\n" ^
  "  | \"smon S \<Longrightarrow> um S (x * x) 0\"";
(*as 45f662f: S's text on line 1, then on line 2*)
val _ = says "an occurrence that the entry does not report, beside one that it does" um
  (false, map (fn l => one_key_at (l, l) "S" "smon S" "*") [1, 2]);
val _ =
  trials_are "an occurrence that the entry does not report, beside one that it does" um
    [1, 1, 1, 1, 2];

(*one reading of the batch for each rank: in the batch R is a nat smon, so the reading for R's
  entry fails, and that for S's, the next rank, stands*)
val u3 =
  "inductive u3 for S :: \"'a::times smon\" where " ^
  "\"smon R \<Longrightarrow> smon S \<Longrightarrow> u3 S (x * y) R\" | \"u3 S (z::'a) (Q :: nat smon)\"";
(*as 45f662f*)
val _ = says "two entries in one clause, one that does not fit in the batch: the other's warning"
  u3 (false, [on_S]);
(*R's and S's all_fit alone, then the batch for R's and for S's*)
val _ = trials_are "two entries in one clause, one that does not fit in the batch" u3 [1, 1, 2, 2];

(*from ML: the calls on one term each, the field's path with each*)
val _ =
  let
    val fixed =
      #2 (Proof_Context.add_fixes
        (map (fn (x, T) => (Binding.name x, SOME T, NoSyn))
          [("S", \<^typ>\<open>'a smon\<close>), ("G", \<^typ>\<open>'a grp\<close>), ("x", \<^typ>\<open>'a\<close>),
           ("y", \<^typ>\<open>'a\<close>)])
        \<^context>);
    val separate = Proof_Context.separate_statements fixed;
    val [t1, t2, t3] =
      map (Syntax.parse_prop fixed)
        ["smon S \<Longrightarrow> x * y = y * x", "grp G \<Longrightarrow> x \<otimes> y = y \<otimes> x",
         "smon S \<Longrightarrow> x * x = x"];
    val whole = Concept_Notation.unmarked_structures separate [("one", [t1]), ("two", [t2, t3])];
  in
    entries_are "statements of their own, two fields of one and two terms: an entry each" whole
      [("Marks_Test.smon", free "S", concept_typ "smon" a, true, [("one", ["_infix_star"])]),
       ("Marks_Test.grp", free "G", concept_typ "grp" a, true, [("two", ["_infix_otimes"])]),
       ("Marks_Test.smon", free "S", concept_typ "smon" a, true, [("two", ["_infix_star"])])]
  end;
(*from ML: p, fixed without a type, has its type from t2 in the batch; t3's entry does not fit
  there, and t1's is in the same reading of the batch*)
val _ =
  let
    val fixed =
      #2 (Proof_Context.add_fixes
        ((Binding.name "p", NONE, NoSyn) ::
          map (fn (x, T) => (Binding.name x, SOME T, NoSyn))
            [("S", \<^typ>\<open>'a smon\<close>), ("x", \<^typ>\<open>'a\<close>), ("y", \<^typ>\<open>'a\<close>)])
        \<^context>);
    val separate = Proof_Context.separate_statements fixed;
    val [t1, t2, t3] =
      map (Syntax.parse_prop fixed)
        ["smon S \<Longrightarrow> x * y = y * x", "p (Suc 0)",
         "smon S \<Longrightarrow> p n \<Longrightarrow> p (n * n)"];
    fun on_S_at path =
      [("Marks_Test.smon", free "S", concept_typ "smon" a, true, [(path, ["_infix_star"])])];
  in
    entries_are "an entry that does not fit in the batch: no entry in its reading"
      (Concept_Notation.unmarked_structures separate [("one", [t1]), ("two", [t2, t3])]) [];
    entries_are "the same term alone, a batch of one statement: its own answer"
      (Concept_Notation.unmarked_structures separate [("two", [t3])]) (on_S_at "two")
  end;
\<close>

section \<open>Variables of a proof named like the package's own (audit N2, N3, N4)\<close>

text \<open>A variable fixed in a proof has an internal name: \<open>structure_1__\<close> for \<open>fix structure_1\<close>, the
  name a copy of a mark's structure would get, \<open>copy0_0__\<close> the name of a closure's slot.  The
  copies and slots are named apart from the variables of the context and of the structure.  A
  binder that a message opens is named apart from the structures of the sources.\<close>

definition mpick :: "'a mon \<Rightarrow> 'a mon \<Rightarrow> 'a mon" where "mpick G H = G"
consts gpair :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"

ML \<open>
val ctxt = \<^context>;
fun in_proof fixes =
  #2 (Proof_Context.add_fixes
    (map (fn (x, T) => (Binding.name x, SOME (Syntax.read_typ ctxt T), NoSyn)) fixes)
    (Variable.set_body true ctxt));
val _ = check "a copy named apart from a variable of the proof in the structure"
  (reads_prop (in_proof [("structure_1", "nat mon")])
    "mon (mpick structure_1 H) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::nat) \<otimes> y = z"
    "mon (mpick structure_1 H) \<Longrightarrow> mon.mult (mpick structure_1 H) (x::nat) y = z");
(*type inference reads the type of a fixed variable by its name*)
val _ = check "a copy named apart from a variable of the proof elsewhere"
  (reads_prop (in_proof [("structure_1", "int mon")])
    "mon (mpick G H) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::nat) \<otimes> y = z"
    "mon (mpick G H) \<Longrightarrow> mon.mult (mpick G H) (x::nat) y = z");
val _ = check "a slot of a closure named apart from a variable of the proof"
  (reads_prop (in_proof [("copy0_0", "'a grp")])
    "grp (gpair copy0_0 B) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = z"
    "grp (gpair copy0_0 B) \<Longrightarrow> mon.mult (grp.mon (gpair copy0_0 B)) (x::'a) y = z");
(*the type error prints the operator: the bound variable's structure is written, as for a binder
  of another name; the bare form would read the mark's structure G, or the stand-in S for the
  copy of the abstraction in the mark's structure*)
fun type_error_is name s operator =
  let
    val msg = message (fn () => Syntax.read_prop ctxt s);
    val expected =
      cat_lines
        ["Type unification failed: Clash of types \"bool\" and \"_ \<Rightarrow> _\"", "",
         "Type error in application: incompatible operand type", "",
         "Operator:  " ^ operator, "Operand:   True :: bool", ""];
  in check (name ^ ", got:\n" ^ msg) (msg = expected) end;
val _ =
  type_error_is "a binder named like the structure of a mark"
    "mon G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (\<lambda>G :: 'a mon. carrier\<^bsub>G\<^esub>) = True"
    "(=) (\<lambda>G. carrier\<^bsub>G\<^esub>) :: ('a mon \<Rightarrow> 'a set) \<Rightarrow> bool";
val _ =
  type_error_is "a binder named like the stand-in for a copy in a mark's structure"
    "mon (h (\<lambda>x::nat. x)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (\<lambda>S::nat \<Rightarrow> nat. carrier\<^bsub>h S\<^esub>) = True"
    "(=) (\<lambda>S. carrier\<^bsub>h S\<^esub>) :: ((nat \<Rightarrow> nat) \<Rightarrow> ??'a set) \<Rightarrow> bool";
\<close>


section \<open>Bindings in the parse-time disambiguation (4.7, 9.1, §14 item 91)\<close>

text \<open>Where a text has several parse trees, each tree is checked alone with the bindings substituted,
  so a text with bindings reads as the text written out.  \<open>\<boxplus>\<close>, \<open>PICK\<close> and \<open>TEST\<close> are each
  written for two constants: a text with one of them has two parse trees, as the option
  \<open>overloaded_syntax\<close> is off, to the end of this theory.\<close>

declare [[overloaded_syntax = false]]

definition dn :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "dn x y = x + y"
definition di :: "int \<Rightarrow> int \<Rightarrow> int" where "di x y = x + y"
notation dn (infixl \<open>\<boxplus>\<close> 65) and di (infixl \<open>\<boxplus>\<close> 65)

definition pick_nat :: "'a \<times> nat \<Rightarrow> bool" where "pick_nat p = True"
definition pick_int :: "'a \<times> int \<Rightarrow> bool" where "pick_int p = True"
notation pick_nat (\<open>PICK _\<close> [1000] 999) and pick_int (\<open>PICK _\<close> [1000] 999)

definition test_mg :: "nat mg \<Rightarrow> bool" where "test_mg K = True"
definition test_nat :: "nat \<Rightarrow> bool" where "test_nat n = True"
notation test_mg (\<open>TEST _\<close> [1000] 999) and test_nat (\<open>TEST _\<close> [1000] 999)

inductive dr :: "nat \<Rightarrow> bool" where
  a: "dr n" if "?a \<boxplus> ?a = ?a" abbrevs ?a = "0::nat"

ML \<open>
val ctxt = \<^context>;
val thy = \<^theory>;
fun same_rule thm s = Thm.prop_of thm aconv Logic.varify_global (Syntax.read_prop ctxt s);
val _ = check "the type of a binding chooses the parse tree of a rule"
  (same_rule @{thm dr.a} "dn 0 0 = (0::nat) \<Longrightarrow> dr n");
val _ = check "control: a binding without a type leaves the rule ambiguous"
  (case run thy ("inductive dr2 :: \"nat \<Rightarrow> bool\" where " ^
      "\"dr2 n\" if \"?a \<boxplus> ?a = ?a\" abbrevs ?a = \"x\"") of
    SOME msg => String.isSubstring "2 terms are type correct" msg
  | NONE => false);
val _ = check "Specification.parse_prop_abbrevs: the type of a binding chooses the parse tree"
  (Syntax.check_prop ctxt (Specification.parse_prop_abbrevs ctxt [(("a", 0), "0::nat")] "?a \<boxplus> ?a = ?a")
    aconv Syntax.read_prop ctxt "(0::nat) \<boxplus> 0 = 0");

(*the mark in another proposition: no tree sees it, as written out; a binding no longer hides its
  right-hand side from the trees*)
val statement = "lemma fixes G :: \"'a grp\" and x y :: 'a ";
fun no_tree_well_formed text =
  (case run thy (statement ^ text) of
    SOME msg => String.isPrefix "Ambiguous input" msg andalso
      String.isSubstring "no implicit structure here provides it" msg
  | NONE => false);
val _ = check "control: written out, a mark in another proposition leaves no tree well-formed"
  (no_tree_well_formed
    "assumes \"grp G \<lbrakk>structure\<rbrakk>\" shows \"PICK (x \<otimes> y, 0::nat)\" oops");
val _ = check "a binding in the ambiguous text, the mark in another proposition: as written out"
  (no_tree_well_formed ("abbrevs ?p = \"x \<otimes> y\" assumes \"grp G \<lbrakk>structure\<rbrakk>\" " ^
    "shows \"PICK (?p, 0::nat)\" oops"));
\<close>

lemma fixes G :: "'a grp" and x y :: 'a
  abbrevs ?g = "grp G \<lbrakk>structure\<rbrakk>"
  shows "?g \<longrightarrow> PICK (x \<otimes> y, 0::nat)"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "a mark in a right-hand side governs the tree being checked"
      (reads_prop ctxt "?thesis" "grp G \<lbrakk>structure\<rbrakk> \<longrightarrow> PICK (x \<otimes> y, 0::nat)" andalso
       reads_prop ctxt "?thesis" ("grp G \<longrightarrow> pick_nat (" ^ on "G" "x" "y" ^ ", 0::nat)"));
  \<close>
  oops

lemma fixes G :: "'a grp" and x y :: 'a
  abbrevs ?g = "grp G \<lbrakk>structure\<rbrakk>"
  shows "?g \<and> ?g \<longrightarrow> PICK (x \<otimes> y, 0::nat)"
proof -
  ML_val \<open>
    val _ = check "the same right-hand side with a mark twice in one proposition"
      (reads_prop \<^context> "?thesis" ("grp G \<and> grp G \<longrightarrow> pick_nat (" ^ on "G" "x" "y" ^ ", 0::nat)"));
  \<close>
  oops

lemma fixes G :: "nat mg"
  structure "qf G" :: "nat mg" (is ?X)
  abbrevs ?K = "qf G"
  shows "TEST ?X \<and> TEST ?K"
proof -
  ML_val \<open>
    val _ = check "(is ?X) and abbrevs choose the parse tree (§14 item 91)"
      (reads_prop \<^context> "?thesis" "test_mg (qf G) \<and> test_mg (qf G)");
  \<close>
  oops


section \<open>Structures left unmarked in a text with two parse trees (9.5)\<close>

ML \<open>
val says = says_in \<^theory>;
val _ = says "a text with two parse trees: one warning, from the command's check"
  (fix_S ^ "shows \"smon S \<Longrightarrow> PICK (x * y, 0::nat)\" oops") (false, [on_S]);
(*alone the conclusion reads by times; with the other propositions x is of type 'a*)
val _ = says "a text with two parse trees, the one left refused by the command's check: once"
  (fix_S ^ "and a :: 'a assumes \"smon S\" and \"x = a\" shows \"PICK (x * y, 0::nat)\" oops")
  (true, [on_S]);
val _ = says "a text whose parse trees all fail: nothing (design D 14, item 106)"
  (fix_S ^ "and x y :: 'a shows \"smon S \<Longrightarrow> PICK (x * y, 0::nat)\" oops") (true, []);

val S_ctxt =
  #2 (Proof_Context.add_fixes [(\<^binding>\<open>S\<close>, SOME \<^typ>\<open>'a smon\<close>, NoSyn)] \<^context>);
val _ =
  reported S_ctxt "the tree left of two"
    "smon S \<lbrakk>structure\<rbrakk> \<Longrightarrow> PICK ((x::'a) * y, 0::nat)";
\<close>

end
