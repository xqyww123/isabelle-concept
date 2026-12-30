theory Explicit_Test
  imports Concept.Concept
begin

text \<open>Written structures \<open>k\<^bsub>r\<^esub>\<close> (notation plan 6.4 first step (c), 6.3.9, R1, R2.2; texts in 10.1).
  Every failed check fails the build.\<close>

ML \<open>
fun check name b = if b then () else error ("Explicit_Test: failed: " ^ name);
fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));
fun symbol concept name mx thy =
  let
    val {term, ...} =
      the (find_first (fn e: Concept_Notation.own => #key e = name)
        (Concept_Notation.own_entries thy concept));
  in Concept_Notation.declare_notation {concept = concept, name = name, term = term, mixfix = mx} thy end;
fun reads ctxt s e = Syntax.read_term ctxt s aconv Syntax.read_term ctxt e;
\<close>

concept 'a mon = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"
concept 'a grp = "'a mon" + gi :: "'a \<Rightarrow> 'a" + assumes triv2: "True"

setup \<open>symbol \<^const_name>\<open>mon\<close> "mult" (Infixl (Input.string "\<otimes>", 70, Position.no_range))\<close>

ML \<open>
val ctxt0 = \<^context>;
val ([_, _], ctxt) =
  Proof_Context.add_fixes
    [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn), (\<^binding>\<open>M\<close>, SOME \<^typ>\<open>'a mon\<close>, NoSyn)] ctxt0;

(*by the type of the structure: its owner's table*)
val _ = check "x \<otimes>\<^bsub>G\<^esub> y" (reads ctxt "x \<otimes>\<^bsub>G\<^esub> y" "mon.mult (grp.mon G) x y");
val _ = check "carrier\<^bsub>G\<^esub>" (reads ctxt "carrier\<^bsub>G\<^esub>" "mon.carrier (grp.mon G)");
val _ = check "gi\<^bsub>G\<^esub> x" (reads ctxt "gi\<^bsub>G\<^esub> x" "grp.gi G x");
val _ = check "carrier\<^bsub>M\<^esub>" (reads ctxt "carrier\<^bsub>M\<^esub>" "mon.carrier M");
val _ = check "a structure with a written type"
  (reads ctxt "carrier\<^bsub>(K :: 'b grp)\<^esub>" "mon.carrier (grp.mon (K :: 'b grp))");

(*C K: by C, the views composed onto K*)
val _ = check "carrier\<^bsub>mon G\<^esub>"
  (reads ctxt "carrier\<^bsub>mon G\<^esub>" "mon.carrier (grp.mon G)");
val _ = check "x \<otimes>\<^bsub>mon M\<^esub> y" (reads ctxt "x \<otimes>\<^bsub>mon M\<^esub> y" "mon.mult M x y");
val _ = check "C does not provide k"
  (message (fn () => Syntax.read_term ctxt "gi\<^bsub>mon G\<^esub> x") =
    SOME "The name \"gi\<^bsub>mon G\<^esub>\" cannot be resolved: \"mon\" does not provide \"gi\"");
(*inside a proof a fixed variable has an internal name; the message prints the name the user wrote*)
val _ =
  let
    val ([g], ctxt_body) =
      Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn)]
        (Variable.set_body true ctxt0);
  in
    check "the fixed variable is internal" (g <> "G");
    check "C does not provide k, inside a proof"
      (message (fn () => Syntax.read_term ctxt_body "gi\<^bsub>mon G\<^esub> x") =
        SOME "The name \"gi\<^bsub>mon G\<^esub>\" cannot be resolved: \"mon\" does not provide \"gi\"")
  end;

(*a structure whose type is unknown before inference (R2.3, R6.2): a placeholder with a copy*)
val _ = check "the type fixed by a concept predicate"
  (reads ctxt "x \<in> carrier\<^bsub>H\<^esub> \<and> grp H" "x \<in> mon.carrier (grp.mon H) \<and> grp H");
val _ = check "the type fixed by an equation"
  (reads ctxt "x \<in> carrier\<^bsub>K\<^esub> \<and> K = G" "x \<in> mon.carrier (grp.mon K) \<and> K = G");
val _ = check "a monoid"
  (reads ctxt "x \<in> carrier\<^bsub>K\<^esub> \<and> K = M" "x \<in> mon.carrier K \<and> K = M");
val _ = check "C K with K of unknown type"
  (reads ctxt "carrier\<^bsub>mon H\<^esub> = {}" "mon.carrier H = {}");
(*a bound variable with a written type reads like a declared one, at -200 (R6.1)*)
val _ = check "a typed binder"
  (reads ctxt "\<forall>N :: 'b grp. x \<otimes>\<^bsub>N\<^esub> y = y" "\<forall>N :: 'b grp. mon.mult (grp.mon N) x y = y");
val _ = check "a typed binder: Isabelle's own error for an ill-typed operand"
  (case message (fn () => Syntax.read_term ctxt "\<forall>N :: 'b grp. (b::bool) \<otimes>\<^bsub>N\<^esub> y = y") of
    SOME m => String.isPrefix "Type unification failed" m
  | NONE => false);
val undetermined = message (fn () => Syntax.read_term ctxt "carrier\<^bsub>H\<^esub> = {}");
val _ = check "the type of the structure is not determined"
  (undetermined = SOME (cat_lines
    ["Ambiguous name \"carrier\<^bsub>H\<^esub>\": the type of \"H\" is not determined",
     "Candidates:",
     "  mon.carrier (grp.mon H)  : 'a set    (if H :: 'a grp)",
     "  mon.carrier H            : 'a set    (if H :: 'a mon)",
     "Please annotate \"H\" with its type"]));

(*no concept on the type provides the key*)
val _ = check "no concept on the type"
  (message (fn () => Syntax.read_term ctxt "gi\<^bsub>M\<^esub> x") =
    SOME "The name \"gi\<^bsub>M\<^esub>\" cannot be resolved: no concept with the type \"'a mon\" of \"M\" provides \"gi\"");
\<close>

text \<open>Candidates of two owners with the same term, which does not take the structure: one line
  each, as their conditions differ (12.1: candidates with the same typed term are listed once).\<close>

context mon begin
definition twof :: nat where "twof = 2"
end

ML \<open>
val _ = check "the same term of two owners: two lines"
  (message (fn () => Syntax.read_term \<^context> "twof\<^bsub>G\<^esub> = (2::nat)") = SOME (cat_lines
    ["Ambiguous name \"twof\<^bsub>G\<^esub>\": the type of \"G\" is not determined",
     "Candidates:",
     "  mon.twof  : nat    (if G :: 'a grp)",
     "  mon.twof  : nat    (if G :: 'a mon)",
     "Please annotate \"G\" with its type"]));
\<close>

ML \<open>
(*printing with a written structure (6.4 "打印" step 3): the printed text reads back*)
fun print ctxt t =
  Protocol_Message.clean_output
    (Print_Mode.setmp [] (fn () => Pretty.unformatted_string_of (Syntax.pretty_term ctxt t)) ());
(*the term up to the names of its type variables*)
fun canonical t =
  let val ren = map_index (fn (i, (a, S)) => ((a, S), TFree ("'t" ^ string_of_int i, S))) (rev (Term.add_tfrees t []))
  in Term.map_types (Term.map_atyps (fn TFree v => the_default (TFree v) (AList.lookup (op =) ren v) | T => T)) t end;
(*t prints as s, and s read from the text alone, no variable declared, is t*)
fun prints ctxt s t =
  let
    val printed = print ctxt t;
    val _ = check ("prints " ^ quote s ^ ", got " ^ quote printed) (printed = s);
    val back = Syntax.read_term ctxt s;
  in check ("reads back " ^ quote s ^ ", got " ^ @{make_string} back) (canonical back aconv canonical t) end;
val G = Free ("G", \<^typ>\<open>'a grp\<close>);
val H = Free ("H", \<^typ>\<open>'a grp\<close>);
val x = Free ("x", \<^typ>\<open>'a\<close>);
val y = Free ("y", \<^typ>\<open>'a\<close>);
val view = Const (\<^const_name>\<open>grp.mon\<close>, \<^typ>\<open>'a grp \<Rightarrow> 'a mon\<close>);
fun mult K = Const (\<^const_name>\<open>mon.mult\<close>, \<^typ>\<open>'a mon \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $ K;
fun carrier K = Const (\<^const_name>\<open>mon.carrier\<close>, \<^typ>\<open>'a mon \<Rightarrow> 'a set\<close>) $ K;
val gi = Const (\<^const_name>\<open>grp.gi\<close>, \<^typ>\<open>'a grp \<Rightarrow> 'a \<Rightarrow> 'a\<close>);
(*G is declared: its concept is known, the view is left out*)
val _ = prints ctxt "x \<otimes>\<^bsub>G\<^esub> y" (mult (view $ G) $ x $ y);
val _ = prints ctxt "carrier\<^bsub>G\<^esub>" (carrier (view $ G));
val _ = prints ctxt "gi\<^bsub>G\<^esub> x" (gi $ G $ x);
(*H is not declared: the concept is written*)
val _ = prints ctxt "carrier\<^bsub>grp H\<^esub>" (carrier (view $ H));
\<close>

context grp
begin
ML \<open>
val ctxt = \<^context>;
(*the structure of the block: its sources*)
val _ = check "carrier\<^bsub>\<S>\<^esub>" (reads ctxt "carrier\<^bsub>\<S>\<^esub>" "mon.carrier (grp.mon \<S>)");
val _ = check "x \<otimes>\<^bsub>\<S>\<^esub> y" (reads ctxt "x \<otimes>\<^bsub>\<S>\<^esub> y" "mon.mult (grp.mon \<S>) x y");
\<close>
end

text \<open>A structure read by type whose type is not determined, where the operands exclude every
  candidate (R2.3; 10.1 A1, the variant for R2.3): all candidates are listed.\<close>

concept 'a ow1 = w1 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes ow1_triv: "True"
concept 'b ow2 = w2 :: "'b \<Rightarrow> bool \<Rightarrow> 'b" + assumes ow2_triv: "True"

context ow1 begin
notation w1 (infixl \<open>\<odot>\<close> 70)
end

context ow2 begin
notation w2 (infixl \<open>\<odot>\<close> 70)
end

ML \<open>
val ctxt = \<^context>;
val _ = check "the type of the structure is not determined, and no candidate fits"
  (message (fn () => Syntax.read_term ctxt "(x::nat) \<odot>\<^bsub>H\<^esub> (s::string) = y") =
    SOME (cat_lines
      ["Notation \"\<odot>\<^bsub>H\<^esub>\" cannot be resolved: no candidate fits its type \"nat \<Rightarrow> char list \<Rightarrow> nat\"",
       "Candidates:",
       "  ow1.w1 H  : 'a \<Rightarrow> 'a \<Rightarrow> 'a      (if H :: 'a ow1)",
       "  ow2.w2 H  : 'a \<Rightarrow> bool \<Rightarrow> 'a    (if H :: 'a ow2)",
       "Please annotate \"H\" with its type"]));
\<close>

text \<open>Refinements on instances of the owner's type are candidates where the structure's type is
  not determined (R2.3; the example of 10.1).\<close>

concept 'a om = oe :: 'a + assumes om_triv: "True"
concept natm = "nat om" + assumes natm_triv: "True"
concept intm = "int om" + assumes intm_triv: "True"

context natm begin
definition bop :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "bop x y = x + y + oe"
notation bop (infixl \<open>\<ominus>\<close> 70)
end

context intm begin
definition bop :: "int \<Rightarrow> int \<Rightarrow> int" where "bop x y = x + y + oe"
notation bop (infixl \<open>\<ominus>\<close> 70)
end

ML \<open>
val ctxt = \<^context>;
(*the type of G comes from the candidates alone: the R2.3 variant of A1, the text of 10.1*)
val _ = check "R2.3: refinements on instances, no candidate fits"
  (message (fn () => Syntax.read_term ctxt "(x::bool) \<ominus>\<^bsub>G\<^esub> y") =
    SOME (cat_lines
      ["Notation \"\<ominus>\<^bsub>G\<^esub>\" cannot be resolved: no candidate fits its type \"bool \<Rightarrow> bool \<Rightarrow> bool\"",
       "Candidates:",
       "  intm.bop G  : int \<Rightarrow> int \<Rightarrow> int    (if G :: int om)",
       "  natm.bop G  : nat \<Rightarrow> nat \<Rightarrow> nat    (if G :: nat om)",
       "Please annotate \"G\" with its type"]));
val _ = check "R2.3: refinements on instances, the operands decide"
  (reads ctxt "(n::nat) \<ominus>\<^bsub>G\<^esub> m" "natm.bop G (n::nat) m");
\<close>

text \<open>A refinement may add a symbol at a type that is no instance of the inherited one (6.16
  invariant 1): by type, the owner's entry is read (6.3.9).  In both orders of declaration.\<close>

concept 'a gact = "'a grp" + assumes gact_triv: "True"
context gact begin
definition act :: "'b \<Rightarrow> 'a \<Rightarrow> 'a" where "act c x = x"
notation act (infixl \<open>\<otimes>\<close> 70)
end

concept 'a ga = gop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes ga_triv: "True"
concept 'a gaa = "'a ga" + assumes gaa_triv: "True"
context gaa begin
definition act2 :: "'b \<Rightarrow> 'a \<Rightarrow> 'a" where "act2 c x = x"
notation act2 (infixl \<open>\<oplus>\<close> 65)
end
context ga begin
notation gop (infixl \<open>\<oplus>\<close> 65)
end

ML \<open>
val ([_, _], ctxt) =
  Proof_Context.add_fixes
    [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn), (\<^binding>\<open>A\<close>, SOME \<^typ>\<open>'a ga\<close>, NoSyn)] \<^context>;
fun isabelle_error s =
  (case message (fn () => Syntax.read_term ctxt s) of
    SOME m => String.isPrefix "Type unification failed" m
  | NONE => false);
val _ = check "a refinement's action at another type: by type, the owner's"
  (reads ctxt "x \<otimes>\<^bsub>G\<^esub> y" "mon.mult (grp.mon G) x y");
val _ = check "a refinement's action at another type: an operand of the action's type"
  (isabelle_error "(n::nat) \<otimes>\<^bsub>G\<^esub> y");
val _ = check "the owner binds later what a refinement bound at another type"
  (reads ctxt "x \<oplus>\<^bsub>A\<^esub> y" "ga.gop A x y");
val _ = check "the owner binds later: an operand of the action's type"
  (isabelle_error "(n::nat) \<oplus>\<^bsub>A\<^esub> y");
\<close>

ML \<open>
val messages_file = \<^master_dir> + \<^path>\<open>explicit_test.out\<close>;
val _ = File.write messages_file "";
fun keep label msg = File.append messages_file ("== " ^ label ^ "\n" ^ the_default "(none)" msg ^ "\n\n");
\<close>

text \<open>A refinement on an instance of the owner's type binds a symbol at a type that no structure
  shares with the owner's entry as the refinement gets it: by type, the owner's entry is read
  (6.3.9); an instance context on such a structure may bind the symbol at that type too (6.16
  item 3).\<close>

context om begin
definition oop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" where "oop x y = oe"
notation oop (infixl \<open>\<boxplus>\<close> 65)
end

context natm begin
definition sop :: "nat set \<Rightarrow> nat set \<Rightarrow> nat set" where "sop A B = A \<union> B \<union> {oe}"
notation sop (infixl \<open>\<boxplus>\<close> 65)
end

ML \<open>
val ([_], ctxt) = Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>nat om\<close>, NoSyn)] \<^context>;
val _ = check "by type, the owner's entry, though a refinement on the type binds the symbol"
  (reads ctxt "x \<boxplus>\<^bsub>G\<^esub> y" "om.oop G x y");
val set_operands = message (fn () => Syntax.read_term ctxt "(A::nat set) \<boxplus>\<^bsub>G\<^esub> B");
val _ = keep "operands of the refinement's type" set_operands;
val _ = check "operands of the refinement's type: Isabelle's own error"
  (case set_operands of SOME m => String.isPrefix "Type unification failed" m | NONE => false);
\<close>

concept_instance nz: om where oe = "0::nat" (transparent) by -

context nz begin
definition nzop :: "nat set \<Rightarrow> nat set \<Rightarrow> nat set" where "nzop A B = A \<inter> B"
notation nzop (infixl \<open>\<boxplus>\<close> 65)
end

text \<open>Names of refinements on instances, by R2.3, and of two owners: the types decide (R2.4
  dropped, its test 7).\<close>

context natm begin
definition half :: "nat \<Rightarrow> nat" where "half n = n div 2 + oe"
end

context intm begin
definition half :: "int \<Rightarrow> int" where "half i = i div 2 + oe"
end

concept 'a tw1 = t1e :: 'a + assumes tw1_triv: "True"
concept 'a tw2 = t2e :: 'a + assumes tw2_triv: "True"

context tw1 begin
definition two :: nat where "two = (if t1e = t1e then 2 else 0)"
end

context tw2 begin
definition two :: int where "two = (if t2e = t2e then 2 else 0)"
end

ML \<open>
val ctxt = \<^context>;
val _ = check "R2.3, a name: the operand decides" (reads ctxt "half\<^bsub>M\<^esub> (3::nat)" "natm.half M (3::nat)");
val _ = check "two owners' names: the type decides" (reads ctxt "two\<^bsub>K\<^esub> = (z::int)" "tw2.two K = (z::int)");
(*the text fixes the type of G elsewhere; the final check sees the same data as where the type
  comes from the candidates (R2.3)*)
val fixed_elsewhere = message (fn () => Syntax.read_term ctxt "x \<ominus>\<^bsub>G\<^esub> y \<and> G = (H :: bool om)");
val _ = keep "the type of G fixed elsewhere in the text" fixed_elsewhere;
val _ = check "the type of G fixed elsewhere in the text"
  (fixed_elsewhere =
    SOME (cat_lines
      ["Notation \"\<ominus>\<^bsub>G\<^esub>\" cannot be resolved: no candidate fits its type \"bool \<Rightarrow> bool \<Rightarrow> bool\"",
       "Candidates:",
       "  intm.bop G  : int \<Rightarrow> int \<Rightarrow> int    (if G :: int om)",
       "  natm.bop G  : nat \<Rightarrow> nat \<Rightarrow> nat    (if G :: nat om)",
       "Please annotate \"G\" with its type"]));
\<close>

text \<open>No pass before zone D's reading: a structure's concept before inference comes from the
  structure term alone (R6.1).  The tests of the decision (PASS_BEFORE_D 5).\<close>

context mon begin
definition pw :: "'a \<Rightarrow> nat \<Rightarrow> 'a" where "pw x n = x"
end

text \<open>A concept that owns its type binds again a name that comes from a type above.\<close>

context grp begin
definition pw :: "'a \<Rightarrow> nat \<Rightarrow> 'a" where "pw x n = gi x"
end

definition pbd7 :: "'a grp \<Rightarrow> 'a set" where "pbd7 G = {x \<in> carrier\<^bsub>G\<^esub>. gi\<^bsub>G\<^esub> x = x}"
definition pbd7_twin :: "'a grp \<Rightarrow> 'a set"
  where "pbd7_twin G = {x \<in> mon.carrier (grp.mon G). grp.gi G x = x}"

ML \<open>
val ctxt0 = \<^context>;
val ([_], ctxt) = Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn)] ctxt0;
fun unchanged ctxt t = Syntax.check_term ctxt t aconv t;

(*1: a placeholder and a view of the step on one undeclared structure, in both orders*)
val pbd1 = Syntax.read_term ctxt0 "x \<in> carrier\<^bsub>H\<^esub> \<and> mon.carrier H = A \<and> grp H";
val _ = check "PBD 1: a placeholder and the step on one undeclared structure"
  (pbd1 aconv Syntax.read_term ctxt0
    "x \<in> mon.carrier (grp.mon H) \<and> mon.carrier (grp.mon H) = A \<and> grp H");
val pbd1' = Syntax.read_term ctxt0 "grp H \<and> mon.carrier H = A \<and> x \<in> carrier\<^bsub>H\<^esub>";
val _ = check "PBD 1, the other order"
  (pbd1' aconv Syntax.read_term ctxt0
    "grp H \<and> mon.carrier (grp.mon H) = A \<and> x \<in> mon.carrier (grp.mon H)");
val _ = check "PBD 1: checked again, unchanged" (unchanged ctxt0 pbd1 andalso unchanged ctxt0 pbd1');

(*2: a key that the owner of the structure's type binds again*)
val _ = check "PBD 2: the owner's own entry" (reads ctxt "pw\<^bsub>G\<^esub> x n = x" "grp.pw G x n = x");
val _ = check "PBD 2: undeclared, as declared"
  (Syntax.read_term ctxt0 "pw\<^bsub>G\<^esub> x n = x \<and> grp G" aconv
    Syntax.read_term ctxt "pw\<^bsub>G\<^esub> x n = x \<and> grp G");

(*4: an ill-typed operand on an undeclared structure.  Where the operands break what every
  candidate shares (the anti-unifier, E1), inference fails there: Isabelle's own error, the
  placeholder printed as written*)
val pbd4_shared = message (fn () => Syntax.read_term ctxt0 "(1::nat) \<otimes>\<^bsub>G\<^esub> True \<and> grp G");
val _ = keep "PBD 4, against the anti-unifier" pbd4_shared;
val _ = check ("PBD 4, against the anti-unifier: Isabelle's own error, got " ^ the_default "(none)" pbd4_shared)
  (case pbd4_shared of
    SOME m => String.isPrefix "Type unification failed" m andalso
      String.isSubstring "Operator:  (\<otimes>\<^bsub>G\<^esub>) 1 :: nat \<Rightarrow> nat" m
  | NONE => false);
(*where they fit the anti-unifier but no candidate: the final check's "no candidate fits"*)
val pbd4 = message (fn () => Syntax.read_term ctxt0 "(b::bool) \<otimes>\<^bsub>G\<^esub> c \<and> grp (G :: nat grp)");
val _ = keep "PBD 4" pbd4;
val _ = check ("PBD 4: no candidate fits, got " ^ the_default "(none)" pbd4)
  (pbd4 = SOME (cat_lines
    ["Notation \"\<otimes>\<^bsub>G\<^esub>\" cannot be resolved: no candidate fits its type \"bool \<Rightarrow> bool \<Rightarrow> bool\"",
     "Candidates:",
     "  mon.mult (grp.mon G)  : nat \<Rightarrow> nat \<Rightarrow> nat"]));
val _ = check "PBD 4: declared, Isabelle's own error"
  (case message (fn () => Syntax.read_term ctxt "(b::bool) \<otimes>\<^bsub>G\<^esub> c \<and> grp (G :: nat grp)") of
    SOME m => String.isPrefix "Type unification failed" m
  | NONE => false);

(*6: the reading does not depend on the step*)
val _ = check "PBD 6: without the step"
  (Syntax.read_term (Config.put Concept_View_Step.enabled false ctxt0) "gi\<^bsub>G\<^esub> x = x \<and> grp G" aconv
    Syntax.read_term ctxt0 "grp.gi G x = x \<and> grp G");

(*7: the parameters of a definition with a signature*)
fun rhs th = #2 (HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of th)));
val _ = check "PBD 7: a definition equals its explicit twin"
  (rhs @{thm pbd7_def} aconv rhs @{thm pbd7_twin_def});
\<close>

text \<open>Printing: a subscript leaves out the views directly above its structure only where the
  printed text gives the structure's concept (P1.1 (一)), or with a concept of the structure's own
  type (P1.1 (二)).  \<open>sq\<close> and the symbol of \<open>dbl\<close> are bound again by grp.\<close>

context mon begin
definition sq :: "'a \<Rightarrow> 'a" where "sq x = x \<otimes> x"
end

context grp begin
definition sq :: "'a \<Rightarrow> 'a" where "sq x = gi x"
end

ML \<open>
local
  fun same src expected =
    let fun read input = Syntax.read_prop \<^context> (Syntax.implode_input input)
    in check (Input.string_of src) (read src aconv read expected) end;
in
  val _ = same \<open>mon G \<lbrakk>structure\<rbrakk> \<Longrightarrow> grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> sq\<^bsub>G\<^esub> (x::nat) = x\<close>
    \<open>mon (grp.mon G) \<Longrightarrow> grp G \<Longrightarrow> mon.sq (grp.mon G) (x::nat) = x\<close>;
  val _ = same \<open>grp G \<lbrakk>structure\<rbrakk> \<Longrightarrow> mon G \<lbrakk>structure\<rbrakk> \<Longrightarrow> sq\<^bsub>G\<^esub> (x::nat) = x\<close>
    \<open>grp G \<Longrightarrow> mon (grp.mon G) \<Longrightarrow> grp.sq G (x::nat) = x\<close>;
end;
\<close>

context mon begin
definition dbl :: "'a \<Rightarrow> 'a" (\<open>_\<sharp>\<close> [1000] 999) where "dbl x = x \<otimes> x"
end

context grp begin
definition dbl :: "'a \<Rightarrow> 'a" (\<open>_\<sharp>\<close> [1000] 999) where "dbl x = gi x"
end

text \<open>A row that takes as an operand what other rows take as the structure: amk's notation on
  \<open>mon.carrier\<close>, whose row comes before those of mon and grp.\<close>

concept 'a amk = ak :: 'a + assumes amk_triv: "True"

context amk begin
notation mon.carrier (\<open>\<guillemotleft>_\<guillemotright>\<close>)
end

ML \<open>
val ctxt0 = \<^context>;
fun schematic t = Term.map_aterms (fn Free ("G", T) => Var (("G", 0), T) | u => u) t;

(*8: a schematic variable named by a concept fact; the step finds its concept in the text*)
(*read back where schematic variables may stand*)
val schematic_ctxt = Proof_Context.set_mode Proof_Context.mode_schematic ctxt0;
val pbd8 = schematic (Syntax.read_prop ctxt0 "grp G \<Longrightarrow> mon.carrier (grp.mon G) = A");
val _ = prints schematic_ctxt "grp ?G \<Longrightarrow> carrier\<^bsub>?G\<^esub> = A" pbd8;
(*without the fact the text does not give it: the concept is written, of the variable's own type*)
val _ = prints schematic_ctxt "carrier\<^bsub>grp ?G\<^esub> = A"
  (schematic (Syntax.read_term ctxt0 "mon.carrier (grp.mon (G :: 'a grp)) = A"));

(*the guard: H occurs only in subscripts, so its concept is not in the text and the second
  subscript keeps its view; with the concept fact, a concept above H's type is written*)
val _ = prints ctxt0 "P (sq\<^bsub>H\<^esub> x) (sq\<^bsub>grp.mon H\<^esub> x)"
  (Syntax.read_term ctxt0 "P (grp.sq H x) (mon.sq (grp.mon H) x)");
val _ = prints ctxt0 "grp H \<longrightarrow> sq\<^bsub>H\<^esub> x = sq\<^bsub>mon H\<^esub> x"
  (Syntax.read_term ctxt0 "grp H \<longrightarrow> grp.sq H x = mon.sq (grp.mon H) x");

(*a symbol that grp binds again, on an operand bound inside the term: both operations fold, so H
  occurs only in subscripts and the second keeps its view; the same with H bound*)
val _ = prints ctxt0 "\<forall>x. P (x\<sharp>\<^bsub>H\<^esub>) (x\<sharp>\<^bsub>grp.mon H\<^esub>)"
  (Syntax.read_term ctxt0 "\<forall>x. P (grp.dbl H x) (mon.dbl (grp.mon H) x)");
val _ = prints ctxt0 "\<forall>H x. P (x\<sharp>\<^bsub>H\<^esub>) (x\<sharp>\<^bsub>grp.mon H\<^esub>)"
  (Syntax.read_term ctxt0 "\<forall>(H :: 'a grp) x. P (grp.dbl H x) (mon.dbl (grp.mon H) x)");

(*an operand only by some of the rows that match: not an operand, H stays in subscripts only*)
val _ = prints ctxt0 "Q carrier\<^bsub>grp H\<^esub> (sq\<^bsub>H\<^esub> x) (sq\<^bsub>grp.mon H\<^esub> x)"
  (Syntax.read_term ctxt0 "Q (mon.carrier (grp.mon H)) (grp.sq H x) (mon.sq (grp.mon H) x)");

(*a bound variable: by the asks in its body*)
val _ = prints ctxt0 "\<forall>H. carrier\<^bsub>grp H\<^esub> = A"
  (Syntax.read_term ctxt0 "\<forall>H :: 'a grp. mon.carrier (grp.mon H) = A");
val _ = prints ctxt0 "\<forall>H. grp H \<longrightarrow> carrier\<^bsub>H\<^esub> = A"
  (Syntax.read_term ctxt0 "\<forall>H :: 'a grp. grp H \<longrightarrow> mon.carrier (grp.mon H) = A");
\<close>

text \<open>Candidates that differ only in type are listed apart, as only candidates with the same typed
  term are listed once (12.1; audit N6): the term of a class 4 assumption of two refinements on
  instances of the owner's type, by type.  The columns of a line by type share the names of the
  type variables (12.2; audit N7): a concept of two type arguments whose major parent takes the
  second.\<close>

concept 'a fto = fop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes fto_triv: "True"

context fto begin
notation fop (infixl \<open>\<oslash>\<close> 70)
end

definition fof :: "'a om \<Rightarrow> 'a fto" where "fof G = undefined"
concept r1 = "nat om" + assumes r1_fto: "fto (fof \<S>)"
concept r2 = "int om" + assumes r2_fto: "fto (fof \<S>)"
concept ('r, 'a) mdl = "'a grp" + smult :: "'r \<Rightarrow> 'a \<Rightarrow> 'a" + assumes mdl_triv: "True"

ML \<open>
val ctxt = \<^context>;
val two_types = message (fn () => Syntax.read_term ctxt "x \<oslash>\<^bsub>G::_ om\<^esub> y");
val _ = keep "candidates with the same text at two types" two_types;
val _ = check ("candidates with the same text at two types: two lines, got:\n" ^
    the_default "(none)" two_types)
  (two_types = SOME (cat_lines
    ["Ambiguous notation \"\<oslash>\<^bsub>G::_ om\<^esub>\"",
     "Candidates:",
     "  fto.fop (fof G)  : nat \<Rightarrow> nat \<Rightarrow> nat",
     "  fto.fop (fof G)  : int \<Rightarrow> int \<Rightarrow> int",
     "Please annotate an operand with its type"]));
val two_arguments = message (fn () => Syntax.read_term ctxt "carrier\<^bsub>M\<^esub> = {}");
val _ = keep "a concept of two type arguments, the type of the structure not determined"
  two_arguments;
val _ = check ("the columns of a line share the names of the type variables, got:\n" ^
    the_default "(none)" two_arguments)
  (two_arguments = SOME (cat_lines
    ["Ambiguous name \"carrier\<^bsub>M\<^esub>\": the type of \"M\" is not determined",
     "Candidates:",
     "  mon.carrier (grp.mon M)  : 'a set    (if M :: 'a grp)",
     "  mon.carrier (mdl.grp M)  : 'b set    (if M :: ('a, 'b) mdl)",
     "  mon.carrier M            : 'a set    (if M :: 'a mon)",
     "Please annotate \"M\" with its type"]));
\<close>

text \<open>A structure whose type is known only in part is read by the part written, and where no
  candidate fits, its message is the one for a structure whose type is not known (5.4, 5.5, 12.2;
  audit N6): all candidates, each with the type it needs for the structure.  So is a variable
  fixed with such a type.\<close>

ML \<open>
val ctxt = \<^context>;
val partly_written = message (fn () => Syntax.read_term ctxt "(x::bool) \<oslash>\<^bsub>G::_ om\<^esub> y");
val _ = keep "a type written in part, no candidate fits" partly_written;
val _ = check ("a type written in part, no candidate fits: all candidates, got:\n" ^
    the_default "(none)" partly_written)
  (partly_written = SOME (cat_lines
    ["Notation \"\<oslash>\<^bsub>G::_ om\<^esub>\" cannot be resolved: no candidate fits its type \"bool \<Rightarrow> bool \<Rightarrow> bool\"",
     "Candidates:",
     "  fto.fop (fof G)  : nat \<Rightarrow> nat \<Rightarrow> nat    (if G :: nat om)",
     "  fto.fop (fof G)  : int \<Rightarrow> int \<Rightarrow> int    (if G :: int om)",
     "Please annotate \"G\" with its type"]));
val partly_nat = Syntax.read_term ctxt "(n::nat) \<oslash>\<^bsub>G::_ om\<^esub> m";
val _ = check ("a type written in part, the operands decide, got:\n" ^ @{make_string} partly_nat)
  (partly_nat aconv Syntax.read_term ctxt "fto.fop (fof (G::nat om)) (n::nat) m");
val ([_], ctxt_partly) =
  Proof_Context.add_fixes
    [(\<^binding>\<open>G\<close>, SOME (Type (\<^type_name>\<open>om\<close>, [dummyT])), NoSyn)] ctxt;
val fixed_partly =
  message (fn () => Syntax.read_term ctxt_partly "(x::bool) \<ominus>\<^bsub>G\<^esub> y");
val _ = keep "a variable fixed with a type written in part, no candidate fits" fixed_partly;
val _ = check ("a variable fixed with a type written in part: as not fixed, got:\n" ^
    the_default "(none)" fixed_partly)
  (fixed_partly = SOME (cat_lines
    ["Notation \"\<ominus>\<^bsub>G\<^esub>\" cannot be resolved: no candidate fits its type \"bool \<Rightarrow> bool \<Rightarrow> bool\"",
     "Candidates:",
     "  intm.bop G  : int \<Rightarrow> int \<Rightarrow> int    (if G :: int om)",
     "  natm.bop G  : nat \<Rightarrow> nat \<Rightarrow> nat    (if G :: nat om)",
     "Please annotate \"G\" with its type"]));
\<close>

text \<open>The structure written in a subscript prints as the rest of the term (8.4): an operation in
  an argument of the structure, and a view that the subscript writes, as \<open>\<otimes>\<close> of the view \<open>eadd\<close>
  does not come into the table of erng, which has \<open>\<otimes>\<close> of its major parent (3.3 item 3).\<close>

consts esh :: "'a \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
concept 'a erng = "'a mon" + eadd: "'a mon" + assumes erng_triv: "True"

ML \<open>
val ([_, _], ctxt) =
  Proof_Context.add_fixes
    [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn), (\<^binding>\<open>R\<close>, SOME \<^typ>\<open>'a erng\<close>, NoSyn)]
    \<^context>;
val _ = prints ctxt "x \<otimes>\<^bsub>esh (a \<otimes>\<^bsub>G\<^esub> a) G\<^esub> y"
  (Syntax.read_term ctxt "mon.mult (grp.mon (esh (mon.mult (grp.mon G) a a) G)) x y");
val _ = prints ctxt "x \<otimes>\<^bsub>eadd\<^bsub>R\<^esub>\<^esub> y"
  (Syntax.read_term ctxt "mon.mult (erng.eadd R) x y");
(*under a binder whose variable is in both subscripts: opened and closed through both payloads*)
val _ = prints ctxt "\<forall>a. x \<otimes>\<^bsub>esh (a \<otimes>\<^bsub>G\<^esub> a) G\<^esub> y = y"
  (Syntax.read_term ctxt "\<forall>a. mon.mult (grp.mon (esh (mon.mult (grp.mon G) a a) G)) x y = y");
\<close>

text \<open>A written structure holds only forms that reading puts in on the spot (5.3 (d), 8.4).
  Under a mark of mon on \<open>grp.mon (epw (plus n 1))\<close>, in a block where \<open>+\<close> has two candidates,
  the subscript writes \<open>+\<^sub>\<emptyset>\<close>: with \<open>+\<close>, reading would not find the mark's structure at
  stage -200 and would read \<open>\<sharp>\<close> by the type, as grp's own.  The mark on \<open>G\<close> keeps the form
  without a subscript from reading back.\<close>

concept 'a pb = pbop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>+\<close> 65) + assumes pb_triv: "True"
consts epw :: "nat \<Rightarrow> 'a grp"

context pb
begin

ML \<open>
val ([_, _], ctxt0) =
  Proof_Context.add_fixes
    [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a mon\<close>, NoSyn), (\<^binding>\<open>n\<close>, SOME \<^typ>\<open>nat\<close>, NoSyn)]
    \<^context>;
val ctxt =
  Proof_Context.read_bracket
    [("G", SOME "'a mon"), ("grp.mon (epw (plus n 1))", SOME "'a mon")] ctxt0;
val t = Syntax.read_term ctxt0 "mon.dbl (grp.mon (epw (plus n 1))) (x::'a)";
val _ = prints ctxt "x\<sharp>\<^bsub>epw (n +\<^sub>\<emptyset> 1)\<^esub>" t;
val _ = check "with + in the subscript it reads as another term"
  (case try (Syntax.read_term ctxt) "x\<sharp>\<^bsub>epw (n + 1)\<^esub>" of
    SOME u => not (canonical u aconv canonical t)
  | NONE => true);
\<close>

end

text \<open>A structure read by type whose type the types of its variables do not fix prints as
  \<open>k\<^bsub>K\<^esub>\<close> only where the candidates at the type that reading infers for it alone are one,
  else as \<open>k\<^bsub>C K\<^esub>\<close>; inside and outside subscripts (8.4).  The owner om lacks \<open>half\<close> and
  \<open>\<ominus>\<close>, which natm on \<open>nat om\<close> and intm on \<open>int om\<close> have.\<close>

consts eom :: "nat \<Rightarrow> 'a om"
consts esc :: "'a \<Rightarrow> 'a om"
consts efn :: "('b \<Rightarrow> 'a) \<Rightarrow> 'a om"
consts eby :: "'a om \<Rightarrow> 'a \<Rightarrow> 'a om"
consts epr :: "'b \<times> 'a \<Rightarrow> 'a om"

ML \<open>
val ([_, _], ctxt) =
  Proof_Context.add_fixes
    [(\<^binding>\<open>n\<close>, SOME \<^typ>\<open>nat\<close>, NoSyn), (\<^binding>\<open>m\<close>, SOME \<^typ>\<open>nat\<close>, NoSyn)]
    \<^context>;
(*eom n alone is ?'a om: natm and intm are candidates*)
val _ = prints ctxt "half\<^bsub>natm (eom n)\<^esub> 3" (Syntax.read_term ctxt "natm.half (eom n) 3");
val _ = prints ctxt "a \<ominus>\<^bsub>natm (eom n)\<^esub> b" (Syntax.read_term ctxt "natm.bop (eom n) a b");
(*also where the type of the operand would decide outside a subscript*)
val _ = prints ctxt "half\<^bsub>natm (eom n)\<^esub> m" (Syntax.read_term ctxt "natm.half (eom n) m");
(*the owner's own key: one candidate at every instance*)
val _ = prints ctxt "x \<boxplus>\<^bsub>eom n\<^esub> y" (Syntax.read_term ctxt "om.oop (eom n) x y");
(*one structure, two keys: the verdict is per key*)
val _ = prints ctxt "half\<^bsub>natm (eom n)\<^esub> 3 = x \<boxplus>\<^bsub>eom n\<^esub> y"
  (Syntax.read_term ctxt "natm.half (eom n) 3 = om.oop (eom n) x y");
(*fixed through an argument that is a variable; not through one that is itself such a constant*)
val _ = prints ctxt "half\<^bsub>esc m\<^esub> 3" (Syntax.read_term ctxt "natm.half (esc m) 3");
val _ = prints ctxt "half\<^bsub>natm (esc 0)\<^esub> 3" (Syntax.read_term ctxt "natm.half (esc 0) 3");
(*of two arguments, the second fixes it; neither does*)
val _ = prints ctxt "half\<^bsub>eby (eom n) m\<^esub> 3" (Syntax.read_term ctxt "natm.half (eby (eom n) m) 3");
val _ = prints ctxt "half\<^bsub>natm (eby (eom n) 0)\<^esub> 3"
  (Syntax.read_term ctxt "natm.half (eby (eom n) 0) 3");
(*an abstraction does not fix it*)
val _ = prints ctxt "half\<^bsub>natm (efn (\<lambda>i. n))\<^esub> 3"
  (Syntax.read_term ctxt "natm.half (efn (\<lambda>i. n)) 3");
(*the type alone is a bare type variable*)
val _ = prints ctxt "x \<otimes>\<^bsub>mon undefined\<^esub> y" (Syntax.read_term ctxt "mon.mult undefined x y");
(*in a subscript*)
val ([_], ctxt_G) = Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>nat grp\<close>, NoSyn)] ctxt;
val _ = prints ctxt_G "x \<otimes>\<^bsub>esh (half\<^bsub>natm (eom n)\<^esub> 3) G\<^esub> y"
  (Syntax.read_term ctxt_G "mon.mult (grp.mon (esh (natm.half (eom n) 3) G)) x y");
\<close>

text \<open>Under a mark of mon on \<open>grp.mon (esh (natm.half (eom n) 3) H)\<close>: with \<open>half\<^bsub>eom n\<^esub>\<close>,
  reading would leave a placeholder in the subscript, would not find the mark's structure at stage
  -200 and would read \<open>\<sharp>\<close> by the type, as grp's own.  The mark on \<open>G\<close> keeps the form without
  a subscript from reading back.\<close>

ML \<open>
val ([_, _], ctxt0) =
  Proof_Context.add_fixes
    [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>nat mon\<close>, NoSyn), (\<^binding>\<open>H\<close>, SOME \<^typ>\<open>nat grp\<close>, NoSyn)]
    ctxt;
val ctxt_marks =
  Proof_Context.read_bracket
    [("G", SOME "nat mon"), ("grp.mon (esh (natm.half (eom n) 3) H)", SOME "nat mon")] ctxt0;
val t = Syntax.read_term ctxt0 "mon.dbl (grp.mon (esh (natm.half (eom n) 3) H)) (x::nat)";
val _ = prints ctxt_marks "x\<sharp>\<^bsub>esh (half\<^bsub>natm (eom n)\<^esub> 3) H\<^esub>" t;
val _ = check "with half\<^bsub>eom n\<^esub> in the subscript it reads as another term"
  (case try (Syntax.read_term ctxt_marks) "x\<sharp>\<^bsub>esh (half\<^bsub>eom n\<^esub> 3) H\<^esub>" of
    SOME u => not (canonical u aconv canonical t)
  | NONE => true);
\<close>

text \<open>A theorem's structure typed alone: \<open>eom ?n\<close> at a schematic type \<open>?'a om\<close>, the key of the
  owner concept, one candidate at its type alone.\<close>

lemma eom_oop: "P (om.oop (eom n) x y) \<Longrightarrow> P (om.oop (eom n) x y)"
  by assumption

ML \<open>
val eom_printed = print \<^context> (Thm.prop_of @{thm eom_oop});
val _ = check ("a theorem's structure at a schematic type, got " ^ eom_printed)
  (String.isSubstring "?x \<boxplus>\<^bsub>eom ?n\<^esub> ?y" eom_printed);
\<close>

text \<open>\<open>epr (0, ?z)\<close> is not fixed by its variables: \<open>0\<close> fixes nothing in the pair.  Typed
  alone, \<open>?z\<close> keeps its type.  In epr_oop that is the schematic \<open>?'a\<close>, which inference takes
  in schematic mode only (else \<open>k\<^bsub>C K\<^esub>\<close> would be printed); in epr_half it is \<open>nat\<close>, which
  leaves natm alone (an unknown type would leave natm and intm).\<close>

lemma epr_oop: "P (om.oop (epr (0::nat, z)) x y) \<Longrightarrow> P (om.oop (epr (0::nat, z)) x y)"
  by assumption

lemma epr_half: "P (natm.half (epr (0::nat, z)) 3) \<Longrightarrow> P (natm.half (epr (0::nat, z)) 3)"
  by assumption

ML \<open>
val epr_oop_printed = print \<^context> (Thm.prop_of @{thm epr_oop});
val _ = check ("a schematic type variable in the structure, got " ^ epr_oop_printed)
  (String.isSubstring "?x \<boxplus>\<^bsub>epr (0, ?z)\<^esub> ?y" epr_oop_printed);
val epr_half_printed = print \<^context> (Thm.prop_of @{thm epr_half});
val _ = check ("a schematic variable typed alone at its type, got " ^ epr_half_printed)
  (String.isSubstring "half\<^bsub>epr (0, ?z)\<^esub> 3" epr_half_printed);
\<close>

text \<open>A theorem's structure with a schematic type variable that the type of the operation lacks
  prints as it does with its types fixed.  In efstx_oop and efstx_eom_oop, \<open>?'b\<close> of \<open>?z\<close> is in the
  term of the structure only; \<open>efstx (eom ?n) ?z\<close> is not fixed by its variables.  In tw1_two,
  \<open>?'a\<close> is in \<open>?'a tw1\<close>, the type of the structure \<open>?T\<close>, but not in \<open>nat\<close>, the type of the
  operation.\<close>

consts efstx :: "'a om \<Rightarrow> 'b \<Rightarrow> 'a om"

lemma efstx_oop: "P (om.oop (efstx (G::'a om) z) x y) \<Longrightarrow> P (om.oop (efstx G z) x y)"
  by assumption

lemma efstx_eom_oop: "P (om.oop (efstx (eom n) z) x y) \<Longrightarrow> P (om.oop (efstx (eom n) z) x y)"
  by assumption

lemma tw1_two: "P (tw1.two T) \<Longrightarrow> P (tw1.two T)"
  by assumption

ML \<open>
val efstx_oop_printed = print \<^context> (Thm.prop_of @{thm efstx_oop});
val _ = check ("a type variable in the structure's term only, got " ^ efstx_oop_printed)
  (String.isSubstring "?x \<boxplus>\<^bsub>efstx ?G ?z\<^esub> ?y" efstx_oop_printed);
val efstx_eom_oop_printed = print \<^context> (Thm.prop_of @{thm efstx_eom_oop});
val _ = check ("the same, the structure typed alone, got " ^ efstx_eom_oop_printed)
  (String.isSubstring "?x \<boxplus>\<^bsub>efstx (eom ?n) ?z\<^esub> ?y" efstx_eom_oop_printed);
val tw1_two_printed = print \<^context> (Thm.prop_of @{thm tw1_two});
val _ = check ("a type variable in the structure's type only, got " ^ tw1_two_printed)
  (String.isSubstring "two\<^bsub>?T\<^esub>" tw1_two_printed);
\<close>

end
