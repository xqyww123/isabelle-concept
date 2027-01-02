theory View_Step_Test
  imports Concept.Concept
begin

text \<open>The step that inserts the views of major parents (SPEC_v4 part 3) on real concept types,
  in the package as it is loaded: reading runs zone D's check, which runs the step.
  The tests are the lines of the model's regression text round6/model_v5/V5_Lines.thy that need
  neither Complex_Main nor coercions, under (S), the step alone; each expected result is the
  model's.  A text that reads is compared, by \<open>aconv\<close>, with the same text with the views written
  by hand, read with the step off; each such reading is printed and read back (SPEC_v4 3.8).
  Every failed check is an error.\<close>


section \<open>The model's stand-ins as concepts\<close>

text \<open>Views: \<open>grp.mon\<close> for the model's \<open>g2m\<close>, \<open>ogrp.grp\<close> for \<open>o2g\<close>, \<open>rng.mon\<close> for \<open>r2m\<close>,
  \<open>mdl.grp\<close> for \<open>m2g\<close>; the view with a qualifier \<open>rng.add\<close> for \<open>radd\<close>.\<close>

concept 'a mon = carrier :: "'a set"
concept 'a grp = "'a mon" + inv :: "'a \<Rightarrow> 'a"
concept 'a ogrp = "'a grp" + less :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
concept 'a rng = "'a mon" + add: "'a grp"
concept ('r, 'a) mdl = "'a grp" + smult :: "'r \<Rightarrow> 'a \<Rightarrow> 'a"

type_synonym 'a cgrp = "'a grp"
type_synonym 'a grp_pred = "'a grp \<Rightarrow> bool"

definition units :: "'a mon \<Rightarrow> 'a set" where "units M = {}"
definition center :: "'a mon \<Rightarrow> 'a set" where "center M = {}"
definition is_mon :: "'a mon \<Rightarrow> bool" where "is_mon M \<longleftrightarrow> True"
definition is_grp :: "'a grp \<Rightarrow> bool" where "is_grp G \<longleftrightarrow> True"
definition is_ogrp :: "'a ogrp \<Rightarrow> bool" where "is_ogrp K \<longleftrightarrow> True"
definition is_cgrp :: "'a cgrp \<Rightarrow> bool" where "is_cgrp G \<longleftrightarrow> True"
definition is_mdl :: "('r, 'a) mdl \<Rightarrow> bool" where "is_mdl X \<longleftrightarrow> True"
definition ginv :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a" where "ginv G x = x"
definition hom :: "'a mon \<Rightarrow> 'b mon \<Rightarrow> ('a \<Rightarrow> 'b) set" where "hom M N = {}"
definition base_pred :: "'s \<Rightarrow> bool" where "base_pred s \<longleftrightarrow> True"

datatype mbox = MBox "nat mon"


section \<open>The checks\<close>

ML \<open>
fun failed msg = error ("View_Step_Test: " ^ msg);

(*the step on or off at reading; printing with every view shown*)
fun step on ctxt = Config.put Concept_View_Step.enabled on ctxt;
fun plain ctxt = Config.put Concept_View_Step.show_concepts true ctxt;
(*printing by the step alone: every uncheck, the hiding last, without zone D's folding*)
fun pr ctxt t =
  Pretty.pure_string_of (Syntax.pretty_term (Config.put Concept_Notation.folding false ctxt) t);
fun normal s = space_implode " " (String.tokens Char.isSpace s);

(*the readers: a term; a proposition in schematic mode; a term in pattern mode*)
fun read_as_term ctxt = Syntax.read_term ctxt;
fun read_as_prop ctxt =
  Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt);
fun read_as_pattern ctxt =
  Syntax.read_term (Proof_Context.set_mode Proof_Context.mode_pattern ctxt);

(*an error of reading: ERROR, also inside a parallel exception; any other exception is a crash*)
fun is_error exn =
  (case Par_Exn.dest exn of
    SOME exns => forall is_error exns
  | NONE => (case exn of ERROR _ => true | _ => false));

datatype reading = Read of term | Read_Error of string;

fun reading read ctxt s =
  (case Exn.result (read ctxt) s of
    Exn.Res t => Read t
  | Exn.Exn exn =>
      if Exn.is_interrupt exn then Exn.reraise exn
      else if is_error exn then Read_Error (Runtime.exn_message exn)
      else failed (quote s ^ " crashes: " ^ Runtime.exn_message exn));

fun the_reading read ctxt s =
  (case reading read ctxt s of
    Read t => t
  | Read_Error msg => failed ("cannot read " ^ quote s ^ ": " ^ msg));

(*SPEC_v4 3.8: the printed text reads back, with the step, as the same term; types aside, as
  the printed text carries none, and up to beta, as printing contracts abbreviations by
  rewriting, which beta-reduces*)
fun round_trip read ctxt t =
  let
    val printed = pr ctxt t;
    val u = the_reading read (step true ctxt) printed;
  in
    if Term.aconv_untyped (Envir.beta_norm t, Envir.beta_norm u) then ()
    else
      failed (quote printed ^ " reads back as " ^ pr (plain ctxt) u ^ ", not as " ^
        pr (plain ctxt) t)
  end;

(*s read with the step is e read without it, e being s with the views written by hand*)
fun reads read ctxt (s, e) =
  let
    val t = the_reading read (step true ctxt) s;
    val u = the_reading read (step false ctxt) e;
  in
    if t aconv u then t
    else failed (quote s ^ " reads as " ^ pr (plain ctxt) t ^ ", expected " ^ pr (plain ctxt) u)
  end;

(*s read with the step is an error*)
fun errs read ctxt s =
  (case reading read (step true ctxt) s of
    Read t => failed (quote s ^ " reads as " ^ pr (plain ctxt) t ^ ", expected an error")
  | Read_Error _ => ());

(*a line: s reads as e and back, or is an error*)
fun line read ctxt (s, SOME e) = round_trip read ctxt (reads read ctxt (s, e))
  | line read ctxt (s, NONE) = errs read ctxt s;

(*an expected text written as A \<Longrightarrow> B \<Longrightarrow> C, in the form Isabelle prints it:
  \<lbrakk>A; B\<rbrakk> \<Longrightarrow> C, premises in parentheses without them*)
fun bracketed p =
  let
    val imp = " \<Longrightarrow> ";
    val syms = Symbol.explode p;
    fun split [] _ cur acc = rev (implode (rev cur) :: acc)
      | split (s :: ss) depth cur acc =
          if depth = 0 andalso s = "\<Longrightarrow>" andalso
            (case (cur, ss) of (" " :: _, " " :: _) => true | _ => false)
          then split (tl ss) depth [] (implode (rev (tl cur)) :: acc)
          else
            split ss (if s = "(" orelse s = "\<lbrakk>" then depth + 1
              else if s = ")" orelse s = "\<rbrakk>" then depth - 1 else depth) (s :: cur) acc;
    val parts = split syms 0 [] [];
    (*q without parentheses around it as a whole*)
    fun unparen q =
      let
        val qs = Symbol.explode q;
        fun whole [] _ = false
          | whole [")"] 1 = true
          | whole (c :: cs) d =
              let val d' = if c = "(" then d + 1 else if c = ")" then d - 1 else d
              in d' > 0 andalso whole cs d' end;
      in
        if not (null qs) andalso hd qs = "(" andalso whole (tl qs) 1
        then implode (take (length qs - 2) (tl qs)) else q
      end;
  in
    if length parts <= 2 then p
    else "\<lbrakk>" ^ space_implode "; " (map unparen (take (length parts - 1) parts)) ^
      "\<rbrakk>" ^ imp ^ List.last parts
  end;

(*t prints as p, white space aside, and reads back as t*)
fun prints read ctxt t p =
  let val printed = pr ctxt t in
    if normal printed = normal (bracketed p) then round_trip read ctxt t
    else failed (pr (plain ctxt) t ^ " prints as " ^ quote printed ^ ", expected " ^ quote p)
  end;

(*s reads as e, prints as p, reads back*)
fun reads_prints read ctxt (s, e, p) = prints read ctxt (reads read ctxt (s, e)) p;

(*the proposition of a theorem is e read without the step, types aside*)
fun is_prop ctxt th e =
  let
    val t = Thm.prop_of th;
    val u = the_reading read_as_prop (step false ctxt) e;
  in
    if Term.aconv_untyped (t, u) then ()
    else failed (pr (plain ctxt) t ^ ", expected " ^ pr (plain ctxt) u)
  end;

(*a theorem is e and prints as p*)
fun thm_prints ctxt th (e, p) = (is_prop ctxt th e; prints read_as_prop ctxt (Thm.prop_of th) p);

(*the pre-terms as the check at stage -200 receives them, without the TYPE terms*)
fun pre_terms ctxt ss =
  map (Syntax.parse_term ctxt) ss
  |> Proof_Context.prepare_sorts ctxt |> #2
  |> Type_Infer_Context.prepare_positions ctxt |> #1;

(*the step at stage -200 without zone D's reading: A0, then A4*)
fun the_step ctxt ts =
  Concept_View_Step.insert_views ctxt (Concept_View_Step.copy_written_types ctxt ts);

(*P1: what the step does to a text, and plain inference on it*)
datatype change = Views_Inserted | Binder_Type_Copied | Unchanged;

fun property_1 ctxt (s, expected) =
  let
    val pre = pre_terms ctxt [s];
    val copied = Concept_View_Step.copy_written_types ctxt pre;
    val stepped = Concept_View_Step.insert_views ctxt copied;
    val plain_pre = try (Type_Infer_Context.infer_types ctxt) pre;
    val plain_copied = try (Type_Infer_Context.infer_types ctxt) copied;
    val agree =
      (case (plain_pre, plain_copied) of
        (NONE, NONE) => true
      | (SOME ts, SOME us) => eq_list (op aconv) (ts, us)
      | _ => false);
    val observed =
      if not (eq_list (op aconv) (copied, stepped)) then Views_Inserted
      else if not (eq_list (op aconv) (pre, copied)) then Binder_Type_Copied
      else Unchanged;
    val ok =
      observed = expected andalso
        (case observed of
          Views_Inserted => is_none plain_pre
        | Binder_Type_Copied => agree
        | Unchanged => true);
  in if ok then () else failed ("P1 on " ^ quote s) end;

(*P2: the step applied twice*)
fun idempotent ctxt s =
  let
    val once = the_step ctxt (pre_terms ctxt [s]);
    val twice = the_step ctxt once;
  in if eq_list (op aconv) (once, twice) then () else failed ("P2 on " ^ quote s) end;

(*P3: one batch, read with the step, is es read without it, and reads the same in the reversed
  order*)
fun batch ctxt (ss, es) =
  let
    val ts = Syntax.read_terms (step true ctxt) ss;
    val ts' = rev (Syntax.read_terms (step true ctxt) (rev ss));
    val us = Syntax.read_terms (step false ctxt) es;
  in
    if not (eq_list (op aconv) (ts, us)) then failed ("the batch " ^ commas_quote ss)
    else if not (eq_list Term.aconv_untyped (ts, ts')) then
      failed ("the batch " ^ commas_quote ss ^ " in the reversed order")
    else ()
  end;

(*in pattern mode: s reads as e, and no abstraction is inserted*)
fun pattern_reads ctxt (s, e) =
  if Term.exists_subterm (fn Abs _ => true | _ => false) (reads read_as_pattern ctxt (s, e))
  then failed ("an abstraction in the pattern " ^ quote s)
  else ();

(*an instantiation of a rule: the proposition e, or an error*)
fun instantiates ctxt label f e =
  (case Exn.result f () of
    Exn.Res th => is_prop ctxt th e
  | Exn.Exn exn =>
      if Exn.is_interrupt exn then Exn.reraise exn
      else failed (label ^ ": " ^ Runtime.exn_message exn));

fun instantiation_fails label f =
  (case Exn.result f () of
    Exn.Res _ => failed (label ^ ": expected an error")
  | Exn.Exn exn =>
      if Exn.is_interrupt exn then Exn.reraise exn
      else if is_error exn then ()
      else failed (label ^ " crashes: " ^ Runtime.exn_message exn));

fun where_P ctxt th s () = Rule_Insts.where_rule ctxt [((("P", 0), Position.none), s)] [] th;
fun of_P ctxt th s () = Rule_Insts.of_rule ctxt ([SOME s], []) [] th;

(*one notation for two constants: what the printed text reads back as, t itself, or the type error
  at an operand, given with its type*)
datatype back = Same | Unreadable of string;

fun reads_back_as ctxt printed t expected =
  (case (reading read_as_term ctxt printed, expected) of
    (Read u, Same) =>
      Term.aconv_untyped (t, u) orelse
        failed (quote printed ^ " reads back as " ^ pr (plain ctxt) u)
  | (Read_Error msg, Unreadable operand) =>
      let val text = Protocol_Message.clean_output msg in
        String.isPrefix "Type unification failed: Clash of types" text andalso
          member (op =) (split_lines text) ("Operand:   " ^ operand) orelse
        failed (quote printed ^ " gives another error: " ^ text)
      end
  | _ => false);

(*s, read without the step, prints as p and reads back with the step and without it*)
fun two_constants ctxt (s, p, with_step, without_step) =
  let
    val t = the_reading read_as_term (step false ctxt) s;
    val printed = pr ctxt t;
  in
    if normal printed <> normal p then failed (quote s ^ " prints as " ^ quote printed)
    else if not (reads_back_as (step true ctxt) printed t with_step) then
      failed (quote printed ^ " read back with the step")
    else if not (reads_back_as (step false ctxt) printed t without_step) then
      failed (quote printed ^ " read back without the step")
    else ()
  end;
\<close>


section \<open>R, I, B: declared structures\<close>

context
  fixes G :: "'a grp" and K :: "'a ogrp" and R :: "'a rng" and M :: "'a mon"
    and x :: 'a and b :: bool and Gs :: "'a grp list" and S :: "'a grp set"
    and N :: "nat grp" and F :: "nat \<Rightarrow> 'a grp" and p :: "'a grp \<times> 'a"
begin

ML_val \<open>
  List.app (line read_as_term \<^context>)
   [("units G", SOME "units (grp.mon G)"),
    ("units K", SOME "units (grp.mon (ogrp.grp K))"),
    ("is_mon K", SOME "is_mon (grp.mon (ogrp.grp K))"),
    ("ginv K", SOME "ginv (ogrp.grp K)"),
    ("units R", SOME "units (rng.mon R)"),
    ("units (rng.add R)", SOME "units (grp.mon (rng.add R))"),
    ("is_grp R", NONE),
    ("G :: 'a mon", SOME "grp.mon G :: 'a mon"),
    ("units (G :: 'a cgrp)", SOME "units (grp.mon (G :: 'a cgrp))"),
    ("is_cgrp G \<and> units G = {}", SOME "is_cgrp G \<and> units (grp.mon G) = {}"),
    ("hom G K", SOME "hom (grp.mon G) (grp.mon (ogrp.grp K))"),
    ("base_pred G", SOME "base_pred G"),
    ("M = G", NONE),
    ("G = M", NONE),
    ("(G :: 'a mon) = M", SOME "(grp.mon G :: 'a mon) = M"),
    ("{G :: 'a mon, M}", SOME "{grp.mon G :: 'a mon, M}"),
    ("map units [G]", NONE),
    ("units (grp.mon G)", SOME "units (grp.mon G)"),
    ("units M", SOME "units M"),
    ("MBox N", SOME "MBox (grp.mon N)"),
    ("units (F 0)", SOME "units (grp.mon (F 0))")]
\<close>

ML_val \<open>
  List.app (line read_as_term \<^context>)
   [("units (id G)", SOME "units (grp.mon (id G))"),
    ("units (fst (G, x))", SOME "units (grp.mon (fst (G, x)))"),
    ("units (if b then G else G)", SOME "units (grp.mon (if b then G else G))"),
    ("units (if b then G else M)", NONE),
    ("units (let H = G in H)", SOME "units (grp.mon (let H = G in H))"),
    ("let H = G in units H", NONE),
    ("units ((\<lambda>H. H) G)", SOME "units (grp.mon ((\<lambda>H. H) G))"),
    ("units (SOME H. H = G)", SOME "units (grp.mon (SOME H. H = G))"),
    ("units (Gs ! 0)", SOME "units (grp.mon (Gs ! 0))"),
    ("units (hd Gs)", SOME "units (grp.mon (hd Gs))"),
    ("units (id K)", SOME "units (grp.mon (ogrp.grp (id K)))"),
    ("units (id G :: 'a grp)", SOME "units (grp.mon (id G :: 'a grp))"),
    ("units (fst p)", SOME "units (grp.mon (fst p))"),
    ("\<forall>H\<in>S. units H = {}", NONE),
    ("\<forall>H\<in>S. units H = {} \<and> is_grp H", SOME "\<forall>H\<in>S. units (grp.mon H) = {} \<and> is_grp H"),
    ("\<forall>H\<in>S. units (H :: 'a grp) = {}", SOME "\<forall>H\<in>S. units (grp.mon (H :: 'a grp)) = {}"),
    ("\<forall>H :: 'a grp \<in> S. units H = {}", SOME "\<forall>H :: 'a grp \<in> S. units (grp.mon H) = {}"),
    ("(if b then units else center) G", NONE),
    ("(\<lambda>H :: 'a mon. units H) G", SOME "(\<lambda>H :: 'a mon. units H) (grp.mon G)"),
    ("(\<lambda>H. units H) G", NONE),
    ("case p of (H, y) \<Rightarrow> units H", NONE),
    ("case p of (H :: 'a grp, y) \<Rightarrow> units H",
      SOME "case p of (H :: 'a grp, y) \<Rightarrow> units (grp.mon H)"),
    ("units (case p of (H, y) \<Rightarrow> H)", SOME "units (grp.mon (case p of (H, y) \<Rightarrow> H))")]
\<close>

ML_val \<open>
  List.app (line read_as_term \<^context>)
   [("\<forall>H :: 'a grp. units H = {}", SOME "\<forall>H :: 'a grp. units (grp.mon H) = {}"),
    ("\<lambda>H :: 'a grp. units H", SOME "\<lambda>H :: 'a grp. units (grp.mon H)"),
    ("(\<lambda>H. units H) :: 'a grp \<Rightarrow> 'a set",
      SOME "(\<lambda>H. units (grp.mon H)) :: 'a grp \<Rightarrow> 'a set"),
    ("(\<lambda>H. is_mon H) :: 'a grp_pred", SOME "(\<lambda>H. is_mon (grp.mon H)) :: 'a grp_pred"),
    ("\<forall>H :: 'a grp. H = M", NONE),
    ("(\<lambda>H :: 'a mon. units H) :: 'a grp \<Rightarrow> 'a set", NONE),
    ("\<forall>H :: 'a grp. x \<in> units H \<and> is_grp H",
      SOME "\<forall>H :: 'a grp. x \<in> units (grp.mon H) \<and> is_grp H"),
    ("\<forall>H :: 'a grp. units (id H) = {}", SOME "\<forall>H :: 'a grp. units (grp.mon (id H)) = {}"),
    ("\<forall>n :: nat. n = n", SOME "\<forall>n :: nat. n = n"),
    ("\<forall>H :: 'a grp. is_grp H", SOME "\<forall>H :: 'a grp. is_grp H"),
    ("\<lambda>Q :: 'a mon \<Rightarrow> bool. Q G", SOME "\<lambda>Q :: 'a mon \<Rightarrow> bool. Q (grp.mon G)")]
\<close>

ML_val \<open>
  List.app (property_1 \<^context>)
   [("units G", Views_Inserted),
    ("M = G", Unchanged),
    ("\<forall>H :: 'a grp. units H = {}", Views_Inserted),
    ("\<forall>H :: 'a grp. is_grp H", Binder_Type_Copied),
    ("\<forall>n :: nat. n = n", Unchanged),
    ("units (id G)", Views_Inserted),
    ("units (if b then G else M)", Unchanged),
    ("\<forall>H\<in>S. units H = {} \<and> is_grp H", Views_Inserted),
    ("x \<in> units (G2 :: 'a mon) \<and> is_grp G2", Views_Inserted),
    ("units (grp.mon G)", Unchanged)]
\<close>

ML_val \<open>
  List.app (idempotent \<^context>)
   ["units K", "\<forall>H :: 'a grp. units H = {}", "units (id G)", "is_grp H \<and> x \<in> units H",
    "case p of (H, z) \<Rightarrow> units (id H) = {} \<and> is_grp H",
    "x \<in> units (G2 :: 'a mon) \<and> is_grp G2",
    "is_grp (G2 :: 'a ogrp) \<and> units (G2 :: 'a grp) = {}"]
\<close>

ML_val \<open>
  List.app (pattern_reads \<^context>)
   [("units (id G) = ?R", "units (grp.mon (id G)) = ?R"),
    ("units G = ?R", "units (grp.mon G) = ?R")]
\<close>

end


section \<open>W, U: structures without a declared type\<close>

ML_val \<open>
  List.app (line read_as_term \<^context>)
   [("x \<in> units (G :: 'a mon) \<and> is_grp G", SOME "x \<in> units (grp.mon G :: 'a mon) \<and> is_grp G"),
    ("is_grp G \<and> x \<in> units (G :: 'a mon)", SOME "is_grp G \<and> x \<in> units (grp.mon G :: 'a mon)"),
    ("is_grp (G :: 'a ogrp) \<and> units (G :: 'a grp) = {}",
      SOME "is_grp (ogrp.grp (G :: 'a ogrp)) \<and> units (grp.mon (ogrp.grp G :: 'a grp)) = {}"),
    ("units (G :: 'a grp) = {} \<and> is_grp (G :: 'a ogrp)",
      SOME "units (grp.mon (ogrp.grp G :: 'a grp)) = {} \<and> is_grp (ogrp.grp (G :: 'a ogrp))"),
    ("is_grp (G :: 'a ogrp) \<and> units G = {}",
      SOME "is_grp (ogrp.grp (G :: 'a ogrp)) \<and> units (grp.mon (ogrp.grp G)) = {}"),
    ("(G :: 'a mon) = L \<and> is_grp G", SOME "(grp.mon G :: 'a mon) = L \<and> is_grp G"),
    ("\<forall>H. units (H :: 'a mon) = {} \<and> is_grp H",
      SOME "\<forall>H. units (grp.mon H :: 'a mon) = {} \<and> is_grp H"),
    ("units (G :: 'a set)", NONE),
    ("is_grp (G :: 'a rng)", NONE)]
\<close>

ML_val \<open>
  List.app (line read_as_term \<^context>)
   [("is_grp G \<and> x \<in> units G", SOME "is_grp G \<and> x \<in> units (grp.mon G)"),
    ("x \<in> units G \<and> is_grp G", SOME "x \<in> units (grp.mon G) \<and> is_grp G"),
    ("units G = {}", SOME "units G = {}"),
    ("is_grp G \<and> is_mon G", SOME "is_grp G \<and> is_mon (grp.mon G)"),
    ("is_grp G \<and> units (rng.add G) = {}", NONE),
    ("\<forall>H. is_grp H \<longrightarrow> units H = {}", SOME "\<forall>H. is_grp H \<longrightarrow> units (grp.mon H) = {}"),
    ("\<forall>H. units H = {} \<longrightarrow> is_grp H", SOME "\<forall>H. units (grp.mon H) = {} \<longrightarrow> is_grp H"),
    (*two untyped binders, one inside the other, of different concepts: the view on the outer
      variable only, then on the inner one only*)
    ("\<forall>H. \<forall>K. units K = {} \<and> is_grp H \<and> units H = {}",
      SOME "\<forall>H. \<forall>K. units K = {} \<and> is_grp H \<and> units (grp.mon H) = {}"),
    ("\<forall>H. \<forall>K. units H = {} \<and> is_grp K \<and> units K = {}",
      SOME "\<forall>H. \<forall>K. units H = {} \<and> is_grp K \<and> units (grp.mon K) = {}"),
    ("x \<in> units (id G) \<and> is_grp G", SOME "x \<in> units (grp.mon (id G)) \<and> is_grp G"),
    ("x \<in> units (id G)", SOME "x \<in> units (id G)"),
    ("is_ogrp (id G) \<and> is_grp G", NONE),
    ("\<forall>H. units (id H) = {} \<and> is_grp H", SOME "\<forall>H. units (grp.mon (id H)) = {} \<and> is_grp H"),
    ("case q of (H, z) \<Rightarrow> units (id H) = {} \<and> is_grp H",
      SOME "case q of (H, z) \<Rightarrow> units (grp.mon (id H)) = {} \<and> is_grp H")]
\<close>

context fixes K :: "'a grp" begin
ML_val \<open>errs read_as_term \<^context> "\<forall>H. units (id H) = {} \<longrightarrow> H = K"\<close>
end

ML_val \<open>
  List.app (batch \<^context>)
   [(["x \<in> units G", "is_grp G"], ["x \<in> units (grp.mon G)", "is_grp G"]),
    (["is_grp G", "units (id G) = {}"], ["is_grp G", "units (grp.mon (id G)) = {}"]),
    (["units (G :: 'a mon) = {}", "is_grp G"], ["units (grp.mon G :: 'a mon) = {}", "is_grp G"]),
    (["units G = {}", "is_mon G"], ["units G = {}", "is_mon G"])]
\<close>


section \<open>S: statements, definitions, printed theorems\<close>

lemma s1:
  fixes G
  assumes "is_grp G"
  shows "x \<in> units G \<Longrightarrow> x \<in> units G"
  by assumption

definition d :: "'a grp \<Rightarrow> 'a set" where "d G = units (id G)"

fun f :: "'a grp \<Rightarrow> 'a set" where "f G = units G"

lemma s2: "units (grp.mon H) = units (grp.mon H)" by (rule refl)

lemma s3: "is_ogrp K \<Longrightarrow> units (grp.mon (ogrp.grp K)) = units (grp.mon (ogrp.grp K))"
  by (rule refl)

lemma s4: "units (grp.mon (ogrp.grp K)) = {} \<longrightarrow> units (grp.mon (ogrp.grp K)) = {}" by blast

lemma s5: "is_grp G \<Longrightarrow> hom (grp.mon G) (grp.mon H) = hom (grp.mon G) (grp.mon H)"
  by (rule refl)

ML_val \<open>
  let val ctxt = \<^context> in
    thm_prints ctxt @{thm s1}
     ("is_grp ?G \<Longrightarrow> ?x \<in> units (grp.mon ?G) \<Longrightarrow> ?x \<in> units (grp.mon ?G)",
      "\<lbrakk>is_grp ?G; ?x \<in> units ?G\<rbrakk> \<Longrightarrow> ?x \<in> units ?G");
    thm_prints ctxt @{thm d_def} ("d ?G = units (grp.mon (id ?G))", "d ?G = units (id ?G)");
    thm_prints ctxt @{thm f.simps} ("f ?G = units (grp.mon ?G)", "f ?G = units ?G");
    thm_prints ctxt @{thm s2}
     ("units (grp.mon ?H) = units (grp.mon ?H)", "units (grp.mon ?H) = units (grp.mon ?H)");
    thm_prints ctxt @{thm s3}
     ("is_ogrp ?K \<Longrightarrow> units (grp.mon (ogrp.grp ?K)) = units (grp.mon (ogrp.grp ?K))",
      "is_ogrp ?K \<Longrightarrow> units ?K = units ?K");
    thm_prints ctxt @{thm s4}
     ("units (grp.mon (ogrp.grp ?K)) = {} \<longrightarrow> units (grp.mon (ogrp.grp ?K)) = {}",
      "units (ogrp.grp ?K) = {} \<longrightarrow> units (ogrp.grp ?K) = {}");
    thm_prints ctxt @{thm s5}
     ("is_grp ?G \<Longrightarrow> hom (grp.mon ?G) (grp.mon ?H) = hom (grp.mon ?G) (grp.mon ?H)",
      "is_grp ?G \<Longrightarrow> hom ?G (grp.mon ?H) = hom ?G (grp.mon ?H)")
  end
\<close>

abbreviation U :: "'a mon \<Rightarrow> 'a set" where "U M \<equiv> center M"

context fixes G :: "'a grp" begin
ML_val \<open>reads_prints read_as_term \<^context> ("U G", "U (grp.mon G)", "U G")\<close>
end


section \<open>T: instantiation, patterns, term bindings, proof bodies\<close>

lemma units_lemma: "is_mon M \<Longrightarrow> units M = units M" by (rule refl)

context
  fixes G :: "'a grp" and K :: "'a ogrp"
begin

ML_val \<open>
  let val ctxt = \<^context> in
    is_prop ctxt @{thm units_lemma[of G]}
      "is_mon (grp.mon G) \<Longrightarrow> units (grp.mon G) = units (grp.mon G)";
    is_prop ctxt @{thm units_lemma[where M = K]}
      "is_mon (grp.mon (ogrp.grp K)) \<Longrightarrow> units (grp.mon (ogrp.grp K)) = units (grp.mon (ogrp.grp K))";
    thm_prints ctxt @{thm units_lemma[of \<open>id G\<close>]}
     ("is_mon (grp.mon (id G)) \<Longrightarrow> units (grp.mon (id G)) = units (grp.mon (id G))",
      "is_mon (id G) \<Longrightarrow> units (id G) = units (id G)")
  end
\<close>

lemma "is_mon (grp.mon G) \<Longrightarrow> units (grp.mon G) = units (grp.mon G)"
  apply (rule_tac M = G in units_lemma)
  apply assumption
  done

lemma "units (id G) = units (id G)" (is "units (id G) = ?R")
proof -
  ML_val \<open>ignore (reads read_as_term \<^context> ("?R", "units (grp.mon (id G))"))\<close>
  show ?thesis by (rule refl)
qed

end

notepad
begin
  fix G :: "'a grp"
  let ?H = G
  ML_val \<open>line read_as_term \<^context> ("units ?H", SOME "units (grp.mon G)")\<close>
  have "is_grp H \<Longrightarrow> is_grp H" by assumption
  ML_val \<open>line read_as_term \<^context> ("units H", SOME "units (grp.mon H)")\<close>
end


section \<open>P, SR: printing and reading back\<close>

context
  fixes G :: "'a grp" and K :: "'a ogrp" and R :: "'a rng" and M :: "'a mon"
    and b :: bool and Gs :: "'a grp list"
begin

ML_val \<open>
  List.app (reads_prints read_as_term \<^context>)
   [("units G", "units (grp.mon G)", "units G"),
    ("units K", "units (grp.mon (ogrp.grp K))", "units K"),
    ("is_mon K", "is_mon (grp.mon (ogrp.grp K))", "is_mon K"),
    ("units R", "units (rng.mon R)", "units R"),
    ("units (rng.add R)", "units (grp.mon (rng.add R))", "units (rng.add R)"),
    ("base_pred (grp.mon G)", "base_pred (grp.mon G)", "base_pred (grp.mon G)"),
    ("grp.mon (ogrp.grp K)", "grp.mon (ogrp.grp K)", "grp.mon K"),
    ("\<forall>H :: 'a grp. is_grp H \<longrightarrow> units H = {}",
      "\<forall>H :: 'a grp. is_grp H \<longrightarrow> units (grp.mon H) = {}",
      "\<forall>H. is_grp H \<longrightarrow> units H = {}"),
    ("\<forall>H :: 'a grp. units H = {}", "\<forall>H :: 'a grp. units (grp.mon H) = {}",
      "\<forall>H. units (grp.mon H) = {}"),
    ("units (grp.mon H) = units (grp.mon H)", "units (grp.mon H) = units (grp.mon H)",
      "units (grp.mon H) = units (grp.mon H)"),
    ("units (id G)", "units (grp.mon (id G))", "units (id G)"),
    ("units (id G :: 'a grp)", "units (grp.mon (id G :: 'a grp))", "units (id G)"),
    ("\<forall>Q. units (grp.mon (ogrp.grp Q)) = {}", "\<forall>Q. units (grp.mon (ogrp.grp Q)) = {}",
      "\<forall>Q. units (ogrp.grp Q) = {}"),
    ("\<forall>Q :: 'a ogrp. units Q = {}", "\<forall>Q :: 'a ogrp. units (grp.mon (ogrp.grp Q)) = {}",
      "\<forall>Q. units (ogrp.grp Q) = {}"),
    ("units (grp.mon H) = {} \<and> grp.mon H = M", "units (grp.mon H) = {} \<and> grp.mon H = M",
      "units H = {} \<and> grp.mon H = M"),
    ("hom G (grp.mon H)", "hom (grp.mon G) (grp.mon H)", "hom G (grp.mon H)"),
    ("M = grp.mon G", "M = grp.mon G", "M = grp.mon G"),
    ("units (grp.mon (ogrp.grp (id K)))", "units (grp.mon (ogrp.grp (id K)))", "units (id K)"),
    ("\<forall>H. units (grp.mon (id H)) = {} \<and> is_grp H",
      "\<forall>H. units (grp.mon (id H)) = {} \<and> is_grp H",
      "\<forall>H. units (id H) = {} \<and> is_grp H"),
    ("units (grp.mon (Gs ! 0))", "units (grp.mon (Gs ! 0))", "units (Gs ! 0)"),
    ("hom (grp.mon H) (grp.mon H)", "hom (grp.mon H) (grp.mon H)", "hom (grp.mon H) (grp.mon H)"),
    ("units (grp.mon (if b then G else G))", "units (grp.mon (if b then G else G))",
      "units (if b then G else G)"),
    ("units (grp.mon (f0 y))", "units (grp.mon (f0 y))", "units (grp.mon (f0 y))")]
\<close>

ML_val \<open>reads_prints read_as_term (plain \<^context>) ("units G", "units (grp.mon G)", "units (grp.mon G)")\<close>

end

ML_val \<open>
  List.app (reads_prints read_as_prop \<^context>)
   [("is_grp ?G \<Longrightarrow> hom ?G (grp.mon ?H) = {}",
      "is_grp ?G \<Longrightarrow> hom (grp.mon ?G) (grp.mon ?H) = {}",
      "is_grp ?G \<Longrightarrow> hom ?G (grp.mon ?H) = {}"),
    ("hom (grp.mon ?G) (grp.mon ?H) = {}", "hom (grp.mon ?G) (grp.mon ?H) = {}",
      "hom (grp.mon ?G) (grp.mon ?H) = {}"),
    ("is_ogrp ?K \<Longrightarrow> units ?K = {}", "is_ogrp ?K \<Longrightarrow> units (grp.mon (ogrp.grp ?K)) = {}",
      "is_ogrp ?K \<Longrightarrow> units ?K = {}")]
\<close>

text \<open>Copied out of its context, a goal reads otherwise: the accepted risk of RULING 6.5.\<close>

ML_val \<open>
  let
    val ctxt_fixed =
      #2 (Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn)] \<^context>);
    val t = reads read_as_term ctxt_fixed ("is_mon G", "is_mon (grp.mon G)");
    val printed = pr ctxt_fixed t;
  in
    if normal printed <> "is_mon G" then failed ("is_mon G prints as " ^ quote printed)
    else
      (case reading read_as_term \<^context> printed of
        Read u =>
          if Term.aconv_untyped (t, u) then failed "is_mon G reads the same at theory level"
          else ()
      | Read_Error msg => failed msg)
  end
\<close>


section \<open>J1: a schematic or free function variable applied to a view stack\<close>

lemma va: "is_grp G \<Longrightarrow> F (grp.mon G) \<Longrightarrow> F (grp.mon G)" for F :: "'a mon \<Rightarrow> bool"
  by assumption
lemma vb: "is_grp G \<Longrightarrow> (\<And>M. is_mon M \<Longrightarrow> P M) \<Longrightarrow> is_mon (grp.mon G) \<Longrightarrow> P (grp.mon G)"
  by blast
lemma vo: "is_ogrp K \<Longrightarrow> P (grp.mon (ogrp.grp K)) \<Longrightarrow> P (grp.mon (ogrp.grp K))"
  by assumption
lemma vk:
  "is_grp G \<Longrightarrow> is_ogrp K \<Longrightarrow> Q (grp.mon G) (grp.mon (ogrp.grp K)) \<Longrightarrow>
    Q (grp.mon G) (grp.mon (ogrp.grp K))"
  by assumption
lemma vi: "(\<And>G. is_grp G \<Longrightarrow> P (grp.mon G)) \<Longrightarrow> is_grp H \<Longrightarrow> P (grp.mon H)" by blast
lemma vq: "\<forall>H. is_grp H \<longrightarrow> P (grp.mon H) \<Longrightarrow> is_grp G \<Longrightarrow> P (grp.mon G)" by blast
lemma vs: "is_grp G \<Longrightarrow> P (units (grp.mon G)) \<Longrightarrow> P (units (grp.mon G))" by assumption

ML_val \<open>
  let val ctxt = \<^context> in
    thm_prints ctxt @{thm va}
     ("is_grp ?G \<Longrightarrow> ?F (grp.mon ?G) \<Longrightarrow> ?F (grp.mon ?G)",
      "\<lbrakk>is_grp ?G; ?F (grp.mon ?G)\<rbrakk> \<Longrightarrow> ?F (grp.mon ?G)");
    thm_prints ctxt @{thm vb}
     ("is_grp ?G \<Longrightarrow> (\<And>M. is_mon M \<Longrightarrow> ?P M) \<Longrightarrow> is_mon (grp.mon ?G) \<Longrightarrow> ?P (grp.mon ?G)",
      "is_grp ?G \<Longrightarrow> (\<And>M. is_mon M \<Longrightarrow> ?P M) \<Longrightarrow> is_mon ?G \<Longrightarrow> ?P (grp.mon ?G)");
    thm_prints ctxt @{thm vo}
     ("is_ogrp ?K \<Longrightarrow> ?P (grp.mon (ogrp.grp ?K)) \<Longrightarrow> ?P (grp.mon (ogrp.grp ?K))",
      "is_ogrp ?K \<Longrightarrow> ?P (grp.mon ?K) \<Longrightarrow> ?P (grp.mon ?K)");
    thm_prints ctxt @{thm vk}
     ("is_grp ?G \<Longrightarrow> is_ogrp ?K \<Longrightarrow> ?Q (grp.mon ?G) (grp.mon (ogrp.grp ?K)) \<Longrightarrow> ?Q (grp.mon ?G) (grp.mon (ogrp.grp ?K))",
      "is_grp ?G \<Longrightarrow> is_ogrp ?K \<Longrightarrow> ?Q (grp.mon ?G) (grp.mon ?K) \<Longrightarrow> ?Q (grp.mon ?G) (grp.mon ?K)");
    thm_prints ctxt @{thm vi}
     ("(\<And>G. is_grp G \<Longrightarrow> ?P (grp.mon G)) \<Longrightarrow> is_grp ?H \<Longrightarrow> ?P (grp.mon ?H)",
      "(\<And>G. is_grp G \<Longrightarrow> ?P (grp.mon G)) \<Longrightarrow> is_grp ?H \<Longrightarrow> ?P (grp.mon ?H)");
    thm_prints ctxt @{thm vq}
     ("\<forall>H. is_grp H \<longrightarrow> ?P (grp.mon H) \<Longrightarrow> is_grp ?G \<Longrightarrow> ?P (grp.mon ?G)",
      "\<forall>H. is_grp H \<longrightarrow> ?P (grp.mon H) \<Longrightarrow> is_grp ?G \<Longrightarrow> ?P (grp.mon ?G)");
    thm_prints ctxt @{thm vs}
     ("is_grp ?G \<Longrightarrow> ?P (units (grp.mon ?G)) \<Longrightarrow> ?P (units (grp.mon ?G))",
      "is_grp ?G \<Longrightarrow> ?P (units ?G) \<Longrightarrow> ?P (units ?G)");
    prints read_as_prop (Config.put show_types true ctxt) (Thm.prop_of @{thm va})
      "is_grp (?G::?'a grp) \<Longrightarrow> (?F::?'a mon \<Rightarrow> bool) (grp.mon ?G) \<Longrightarrow> ?F (grp.mon ?G)"
  end
\<close>

ML_val \<open>
  let
    val t = Thm.prop_of @{thm va};
    val ctxt' = Variable.declare_term t \<^context>;
  in prints read_as_prop ctxt' t "\<lbrakk>is_grp ?G; ?F ?G\<rbrakk> \<Longrightarrow> ?F ?G" end
\<close>


section \<open>J2: the copying walks into a curried abstraction\<close>

lemma un_rule: "P G \<Longrightarrow> P G" for P :: "'a grp \<Rightarrow> bool" by assumption
lemma bin_rule: "P G H \<Longrightarrow> P G H" for P :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool" by assumption
lemma mix_rule: "P n G \<Longrightarrow> P n G" for P :: "nat \<Rightarrow> 'a grp \<Rightarrow> bool" by assumption
lemma og_rule: "P G K \<Longrightarrow> P G K" for P :: "'a grp \<Rightarrow> 'a ogrp \<Rightarrow> bool" by assumption

ML_val \<open>
  let
    val ctxt = \<^context>;
    fun where_ok th s e = instantiates ctxt ("[where P = " ^ s ^ "]") (where_P ctxt th s) e;
    fun where_error th s = instantiation_fails ("[where P = " ^ s ^ "]") (where_P ctxt th s);
    val bin =
      "units (grp.mon ?G) = units (grp.mon ?H) \<Longrightarrow> units (grp.mon ?G) = units (grp.mon ?H)";
  in
    where_ok @{thm bin_rule} "\<lambda>X Y. units X = units Y" bin;
    where_ok @{thm bin_rule} "\<lambda>X Y. units Y = {} \<and> is_grp X"
      "units (grp.mon ?H) = {} \<and> is_grp ?G \<Longrightarrow> units (grp.mon ?H) = {} \<and> is_grp ?G";
    where_ok @{thm bin_rule} "\<lambda>X. \<lambda>Y. units X = units Y" bin;
    where_error @{thm bin_rule} "\<lambda>(X :: 'a grp) Y. units X = units Y";
    where_error @{thm bin_rule} "\<lambda>X (Y :: 'a mon). units X = units Y";
    where_ok @{thm bin_rule} "\<lambda>X (Y :: 'a grp). units X = units Y" bin;
    where_ok @{thm mix_rule} "\<lambda>n Y. units Y = {}"
      "units (grp.mon ?G) = {} \<Longrightarrow> units (grp.mon ?G) = {}";
    where_ok @{thm og_rule} "\<lambda>X Y. units X = units Y"
      "units (grp.mon ?G) = units (grp.mon (ogrp.grp ?K)) \<Longrightarrow> units (grp.mon ?G) = units (grp.mon (ogrp.grp ?K))";
    where_ok @{thm un_rule} "\<lambda>Y. units Y = {}"
      "units (grp.mon ?G) = {} \<Longrightarrow> units (grp.mon ?G) = {}";
    instantiates ctxt "[of \<lambda>X Y. units X = units Y]"
      (of_P ctxt @{thm bin_rule} "\<lambda>X Y. units X = units Y") bin
  end
\<close>

lemma "units (grp.mon G) = units (grp.mon G) \<Longrightarrow> units (grp.mon G) = units (grp.mon G)"
  for G :: "'a grp"
  apply (rule_tac P = "\<lambda>X Y. units X = units Y" and G = G and H = G in bin_rule)
  apply assumption
  done

ML_val \<open>
  List.app (line read_as_term \<^context>)
   [("(\<lambda>X Y. units X = units Y) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool",
      SOME "(\<lambda>X Y. units (grp.mon X) = units (grp.mon Y)) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"),
    ("(\<lambda>n H. units H = {}) :: nat \<Rightarrow> 'a grp \<Rightarrow> bool",
      SOME "(\<lambda>n H. units (grp.mon H) = {}) :: nat \<Rightarrow> 'a grp \<Rightarrow> bool"),
    ("(\<lambda>X Y. units X = units Y) :: 'a grp \<Rightarrow> 'a ogrp \<Rightarrow> bool",
      SOME "(\<lambda>X Y. units (grp.mon X) = units (grp.mon (ogrp.grp Y))) :: 'a grp \<Rightarrow> 'a ogrp \<Rightarrow> bool"),
    ("(\<lambda>X Y Z. units X = units Z) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool",
      SOME "(\<lambda>X Y Z. units (grp.mon X) = units (grp.mon Z)) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"),
    ("(\<lambda>X (Y :: 'a mon). units X = units Y) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool", NONE),
    ("(\<lambda>X Y. units X = units Y) :: 'a mon \<Rightarrow> 'a mon \<Rightarrow> bool",
      SOME "(\<lambda>X Y. units X = units Y) :: 'a mon \<Rightarrow> 'a mon \<Rightarrow> bool"),
    ("(\<lambda>X. (\<lambda>Y. units Y) X) :: 'a grp \<Rightarrow> 'a set", NONE),
    ("(\<lambda>X Y. Y) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a mon", NONE)]
\<close>

ML_val \<open>
  List.app (property_1 \<^context>)
   [("(\<lambda>X Y. units X = units Y) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool", Views_Inserted),
    ("(\<lambda>n H. is_grp H) :: nat \<Rightarrow> 'a grp \<Rightarrow> bool", Binder_Type_Copied),
    ("(\<lambda>X Y. is_grp X \<and> is_grp Y) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool", Binder_Type_Copied),
    ("(\<lambda>X (Y :: 'a mon). units X = units Y) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool", Views_Inserted),
    ("(\<lambda>X Y. Y) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a mon", Binder_Type_Copied)]
\<close>

ML_val \<open>
  List.app (idempotent \<^context>)
   ["(\<lambda>X Y. units X = units Y) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool",
    "(\<lambda>n H. is_grp H) :: nat \<Rightarrow> 'a grp \<Rightarrow> bool",
    "(\<lambda>X Y. units X = units Y) :: 'a grp \<Rightarrow> 'a ogrp \<Rightarrow> bool"]
\<close>


section \<open>J3: views that the one pass keeps\<close>

ML_val \<open>
  List.app (reads_prints read_as_prop \<^context>)
   [("units (grp.mon ?x) = {} \<Longrightarrow> units (grp.mon (id ?x)) = {}",
      "units (grp.mon ?x) = {} \<Longrightarrow> units (grp.mon (id ?x)) = {}",
      "units (grp.mon ?x) = {} \<Longrightarrow> units (grp.mon (id ?x)) = {}"),
    ("units (grp.mon ?x) = {} \<Longrightarrow> units (id ?x) = {}",
      "units (grp.mon ?x) = {} \<Longrightarrow> units (grp.mon (id ?x)) = {}",
      "units (grp.mon ?x) = {} \<Longrightarrow> units (grp.mon (id ?x)) = {}"),
    ("units (grp.mon (id ?G)) = units (grp.mon ?G)",
      "units (grp.mon (id ?G)) = units (grp.mon ?G)",
      "units (grp.mon (id ?G)) = units (grp.mon ?G)"),
    ("units (id ?G) = units (grp.mon ?G)",
      "units (grp.mon (id ?G)) = units (grp.mon ?G)",
      "units (grp.mon (id ?G)) = units (grp.mon ?G)"),
    ("units (grp.mon ?H) = units (grp.mon ?H)",
      "units (grp.mon ?H) = units (grp.mon ?H)",
      "units (grp.mon ?H) = units (grp.mon ?H)"),
    ("units ?H = units (grp.mon ?H)",
      "units (grp.mon ?H) = units (grp.mon ?H)",
      "units (grp.mon ?H) = units (grp.mon ?H)")]
\<close>


section \<open>J4: one notation for two constants\<close>

text \<open>The two constants share the symbol, which is displaced (overloaded syntax, 2.3 of
  ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md): an occurrence is read by the type
  of its operand, before the step inserts a view.  Without folding both print by their names.\<close>

definition uM :: "'a mon \<Rightarrow> 'a set" where "uM M = {}"
definition uG :: "'a grp \<Rightarrow> 'a set" where "uG G = {}"
notation uM (\<open>UU _\<close> [1000] 999)
notation uG (\<open>UU _\<close> [1000] 999)

context fixes G :: "'a grp" and M :: "'a mon" begin
ML_val \<open>
  List.app (two_constants \<^context>)
   [("uM (grp.mon G)", "uM G", Same, Unreadable "G :: 'a grp"),
    ("uG G", "uG G", Same, Same),
    ("uM M", "uM M", Same, Same),
    ("uM (grp.mon (id G))", "uM (id G)", Same, Unreadable "id G :: 'a grp")];
  List.app (line read_as_term \<^context>)
   [("UU G", SOME "uG G"),
    ("UU M", SOME "uM M"),
    ("UU (grp.mon G)", SOME "uM (grp.mon G)"),
    ("UU (id G)", SOME "uG (id G)")]
\<close>
end


section \<open>J_Isar: schematic heads in Isar contexts\<close>

(*both views stay under the head that asks nothing; the stack prints as its composite name (D 7.3)*)
ML_val \<open>
  reads_prints read_as_prop \<^context>
   ("is_grp (ogrp.grp ?K) \<Longrightarrow> ?P (grp.mon (ogrp.grp ?K))",
    "is_grp (ogrp.grp ?K) \<Longrightarrow> ?P (grp.mon (ogrp.grp ?K))",
    "is_grp (ogrp.grp ?K) \<Longrightarrow> ?P (ogrp.mon ?K)")
\<close>

context fixes F :: "'a mon \<Rightarrow> bool" begin
lemma l_in: "is_grp G \<Longrightarrow> F (grp.mon G) \<Longrightarrow> F (grp.mon G)" by assumption
ML_val \<open>
  thm_prints \<^context> @{thm l_in}
   ("is_grp ?G \<Longrightarrow> F (grp.mon ?G) \<Longrightarrow> F (grp.mon ?G)",
    "\<lbrakk>is_grp ?G; F ?G\<rbrakk> \<Longrightarrow> F ?G")
\<close>
end

ML_val \<open>
  thm_prints \<^context> @{thm l_in}
   ("is_grp ?G \<Longrightarrow> ?F (grp.mon ?G) \<Longrightarrow> ?F (grp.mon ?G)",
    "\<lbrakk>is_grp ?G; ?F (grp.mon ?G)\<rbrakk> \<Longrightarrow> ?F (grp.mon ?G)")
\<close>

schematic_goal sg: "is_grp G \<Longrightarrow> ?P (grp.mon G)" for G :: "'a grp"
  ML_val \<open>
    let
      val ctxt = \<^context>;
      val _ =
        (case Proof_Context.def_type ctxt ("P", 0) of
          SOME T =>
            if normal (Pretty.pure_string_of (Syntax.pretty_typ ctxt T)) = "'a mon \<Rightarrow> bool"
            then ()
            else failed "?P is declared at another type"
        | NONE => failed "?P is not declared in the goal's proof");
    in
      reads_prints read_as_prop ctxt
       ("is_grp G \<Longrightarrow> ?P (grp.mon G)", "is_grp G \<Longrightarrow> ?P (grp.mon G)",
        "is_grp G \<Longrightarrow> ?P G")
    end
  \<close>
  oops


section \<open>J_Extra: a term built in ML; curried abstractions\<close>

context fixes G :: "'a grp" begin
ML_val \<open>
  let
    val t =
      Free ("F", \<^typ>\<open>'a mon \<Rightarrow> bool\<close>) $
        (Const (\<^const_name>\<open>grp.mon\<close>, \<^typ>\<open>'a grp \<Rightarrow> 'a mon\<close>) $ Free ("G", \<^typ>\<open>'a grp\<close>));
  in prints read_as_term \<^context> t "F (grp.mon G)" end
\<close>
end

ML_val \<open>
  List.app (line read_as_term \<^context>)
   [("(\<lambda>n X Y. units X = units Y) :: nat \<Rightarrow> 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool",
      SOME "(\<lambda>n X Y. units (grp.mon X) = units (grp.mon Y)) :: nat \<Rightarrow> 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"),
    ("(\<lambda>X. \<lambda>(Y :: 'a grp). \<lambda>Z. units X = units Z) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool",
      NONE),
    ("((\<lambda>X. (\<lambda>Y. units X = units Y) :: 'a grp \<Rightarrow> bool)) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool",
      SOME "((\<lambda>X. (\<lambda>Y. units (grp.mon X) = units (grp.mon Y)) :: 'a grp \<Rightarrow> bool)) :: 'a grp \<Rightarrow> 'a grp \<Rightarrow> bool")]
\<close>


section \<open>Beyond V5_Lines\<close>

text \<open>A major parent that drops a type parameter: texts of round6/model_v5/V5_Own.thy (list
  \<open>texts_mdl\<close>), expected as the model reads them under (S) in out/V5_Own.txt.\<close>

context
  fixes X1 :: "('r1, 'a) mdl" and X2 :: "('r2, 'a) mdl" and b :: bool
begin
ML_val \<open>
  List.app (line read_as_term \<^context>)
   [("units (if b then X1 else X1) = {}",
      SOME "units (grp.mon (mdl.grp (if b then X1 else X1))) = {}"),
    ("units (if b then X1 else X2) = {}", NONE),
    ("\<forall>X :: (_, 'a) mdl. units (if b then X else X) = {}",
      SOME "\<forall>X :: (_, 'a) mdl. units (grp.mon (mdl.grp (if b then X else X))) = {}"),
    ("is_mdl X \<and> units (id X) = {}", SOME "is_mdl X \<and> units (grp.mon (mdl.grp (id X))) = {}"),
    ("units (if b then mdl.grp X1 else mdl.grp X2) = {}",
      SOME "units (grp.mon (if b then mdl.grp X1 else mdl.grp X2)) = {}")]
\<close>
end

text \<open>In the package's own printing, D's folding first: a view directly over a base printed as
  notation stays (D 8.5, SPEC_v4 3.5), and the text reads back as the same term; so does the
  shorter text.\<close>

context fixes R :: "'a rng" begin
ML_val \<open>
  let
    val ctxt = \<^context>;
    val t = reads read_as_term ctxt ("units (rng.add R)", "units (grp.mon (rng.add R))");
    val printed = Pretty.pure_string_of (Syntax.pretty_term ctxt t);
  in
    if printed <> "units (grp.mon add\<^bsub>R\<^esub>)" then failed ("prints as " ^ quote printed)
    else if not (the_reading read_as_term ctxt printed aconv t) then failed (quote printed ^ " reads back otherwise")
    else if not (the_reading read_as_term ctxt "units add\<^bsub>R\<^esub>" aconv t) then
      failed "units add\<^bsub>R\<^esub> reads otherwise"
    else ()
  end
\<close>
end

text \<open>Zone D's trigger (SPEC_v4 3.2, 3.5): at printing its payload is opaque; the same term
  outside a payload is the control.\<close>

context fixes G :: "'a grp" begin
ML_val \<open>
  let
    val ctxt = \<^context>;
    val payload = reads read_as_term ctxt ("units G", "units (grp.mon G)");
    val T = fastype_of payload;
    val trigger =
      Const (\<^const_name>\<open>Pure.concept_notation\<close>, (T --> T) --> T) $ Abs ("k", T, payload);
  in
    if Concept_View_Step.hide ctxt payload aconv payload then
      failed "the control: no view hidden outside a payload"
    else if not (Concept_View_Step.hide ctxt trigger aconv trigger) then
      failed "a view hidden inside a trigger's payload"
    else ()
  end
\<close>
end

text \<open>A batch built in ML in which a variable has an occurrence with a type and one without
  (SPEC_v4 3.3.1, 3.3.3; audit V1): the occurrence with a type gives the variable's concept in
  either order, as every occurrence constrains the variable's type in inference; an occurrence at
  Type_Infer.anyT has no type, as for inference.\<close>

ML_val \<open>
  let
    val ctxt = \<^context>;
    fun checked name ts =
      (case try (Syntax.check_props ctxt) ts of
        SOME us => us
      | NONE => failed (name ^ ": the batch does not read"));
    fun either_order name ts =
      let
        val us = checked name ts;
        val vs = checked (name ^ ", reversed") (rev ts);
      in
        if not (eq_list (op aconv) (us, rev vs))
        then failed (name ^ ": the orders read differently")
        else if not (exists (Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>grp.mon\<close>)) us)
        then failed (name ^ ": no view inserted")
        else ()
      end;
    fun eq t = HOLogic.mk_Trueprop (HOLogic.mk_eq (t, t));
  in
    either_order "an occurrence with a type and one without"
      [eq (Free ("G", \<^typ>\<open>'a grp\<close>)), Syntax.parse_prop ctxt "units G = {}"];
    either_order "an occurrence at anyT"
      [eq (Free ("G", Type_Infer.anyT \<^sort>\<open>type\<close>)),
       Syntax.parse_prop ctxt "is_grp G \<and> units G = {}"]
  end
\<close>

end
