theory Explicit_Merge_Test
  imports Explicit_Lib1 Explicit_Lib2
begin

text \<open>Two meanings of \<open>\<odot>\<^bsub>G\<^esub>\<close> by type, from two concepts without new leaves declared in
  theories that do not import each other (notation plan 6.6 R2.2; the text in 10.1).\<close>

ML \<open>
val ([_], ctxt) = Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn)] \<^context>;
(*the candidates printed by D's printing: the same K, k\<^bsub>K\<^esub> before k\<^bsub>C K\<^esub> (6.4 "打印" step 3 (二))*)
val _ = check "two meanings, the type of the structure declared"
  (message (fn () => Syntax.read_term ctxt "x \<odot>\<^bsub>G\<^esub> y") = SOME (cat_lines
    ["Ambiguous notation \"\<odot>\<^bsub>G\<^esub>\"",
     "Candidates:",
     "  cmult\<^bsub>G\<^esub>  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "  nmult\<^bsub>G\<^esub>  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "Please write one of the above terms"]));
val inferred = message (fn () => Syntax.read_term ctxt "x \<odot>\<^bsub>H\<^esub> y = z \<and> H = G");
val _ = check "two meanings, the type of the structure inferred"
  (inferred = SOME (cat_lines
    ["Ambiguous notation \"\<odot>\<^bsub>H\<^esub>\"",
     "Candidates:",
     "  cmult\<^bsub>H\<^esub>  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "  nmult\<^bsub>H\<^esub>  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "Please write one of the above terms"]));
(*two meanings on a structure that only the placeholder types*)
val alone = message (fn () => Syntax.read_term ctxt "idf\<^bsub>H\<^esub> y");
val _ = check ("two meanings on a structure typed by the placeholder alone, got " ^ the_default "(none)" alone)
  (alone = SOME (cat_lines
    ["Ambiguous name \"idf\<^bsub>H\<^esub>\"",
     "Candidates:",
     "  cg.idf H  : ?'a \<Rightarrow> ?'a",
     "  ng.idf H  : ?'a \<Rightarrow> ?'a",
     "Please write one of the above terms"]));
val _ = check "C K picks one" (reads ctxt "x \<odot>\<^bsub>cg G\<^esub> y" "cg.cmult G x y");
(*by type, the entries of two concepts have no order, though the pattern of one is an instance
  of the other's (E2): a name with two terms is ambiguous; the type still decides between them*)
val pick_x = message (fn () => Syntax.read_term ctxt "pick\<^bsub>G\<^esub> (x::'a)");
val _ = check ("pick\<^bsub>G\<^esub> x: two concepts' entries, no order between them, got " ^ the_default "(none)" pick_x)
  (pick_x = SOME (cat_lines
    ["Ambiguous name \"pick\<^bsub>G\<^esub>\"",
     "Candidates:",
     "  pick\<^bsub>cg G\<^esub>  : 'a \<Rightarrow> 'a",
     "  pick\<^bsub>ng G\<^esub>  : 'a \<Rightarrow> 'a",
     "Please write one of the above terms"]));
val _ = check "pick\<^bsub>G\<^esub> n: the type decides" (reads ctxt "pick\<^bsub>G\<^esub> (n::nat)" "ng.pick G (n::nat)");
(*C K: the concept's entry alone, whatever the type (R2.4 dropped, its test 5)*)
val _ = check "pick\<^bsub>ng G\<^esub> x" (reads ctxt "pick\<^bsub>ng G\<^esub> (x::'a)" "ng.pick G (x::'a)");
val _ = check "pick\<^bsub>cg G\<^esub> n: Isabelle's own error"
  (case message (fn () => Syntax.read_term ctxt "pick\<^bsub>cg G\<^esub> (n::nat)") of
    SOME m => String.isPrefix "Type unification failed" m
  | NONE => false);
(*the owner's entry and a refinement's own, declared in theories that do not import each other:
  both are candidates (6.3.9)*)
val _ = check "the owner's entry and a refinement's own after a merge"
  (message (fn () => Syntax.read_term ctxt "center\<^bsub>G\<^esub>") = SOME (cat_lines
    ["Ambiguous name \"center\<^bsub>G\<^esub>\"",
     "Candidates:",
     "  center\<^bsub>grp G\<^esub>  : 'a set",
     "  center\<^bsub>ng G\<^esub>   : 'a set",
     "Please write one of the above terms"]));
\<close>

text \<open>A structure whose type is known in part (the structure of a source, 11.2 item 11).\<close>

definition mk :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" where "mk G H = G"

ML \<open>
val ctxt = \<^context>;
(*a structure whose type is known in part, two copies: the candidate lines take the copies*)
val _ = check "two meanings, the structure a constant applied to two copies"
  (message (fn () => Syntax.read_term ctxt "x \<odot>\<^bsub>mk G H\<^esub> (y::'a)") = SOME (cat_lines
    ["Ambiguous notation \"\<odot>\<^bsub>mk G H\<^esub>\"",
     "Candidates:",
     "  cmult\<^bsub>mk G H\<^esub>  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "  nmult\<^bsub>mk G H\<^esub>  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "Please write one of the above terms"]));
val _ = check "C K picks one, K with two copies"
  (reads ctxt "x \<odot>\<^bsub>cg (mk G H)\<^esub> (y::'a)" "cg.cmult (mk G H) (x::'a) y");
\<close>

lemma fixes G :: "'a grp" assumes "grp G" (structure) shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val here = Protocol_Message.clean_output (Position.here (#pos (hd (#outer (Proof_Context.marks_of ctxt)))));
    val msg = message (fn () => Syntax.read_term ctxt "x \<odot>\<^bsub>G\<^esub> y");
    val expected = cat_lines
      ["Ambiguous notation \"\<odot>\<^bsub>G\<^esub>\": \"grp G\"" ^ here ^ " does not provide \"\<odot>\"",
       "Candidates:",
       "  (\<odot>\<^bsub>cg G\<^esub>)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
       "  (\<odot>\<^bsub>ng G\<^esub>)  : 'a \<Rightarrow> 'a \<Rightarrow> 'a"];
    val _ =
      if msg = SOME expected then ()
      else error ("Explicit_Merge_Test: failed: B10: " ^ the_default "(none)" msg);
  \<close>
  show ?thesis ..
qed

ML \<open>
val ctxt = \<^context>;
val _ = check "a structure with a constant at its head: the source on it first (marks plan 4.4 step 2)"
  (Syntax.read_prop ctxt "cg (undefined :: 'a grp) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<odot>\<^bsub>undefined\<^esub> y = z" aconv
    Syntax.read_prop ctxt "cg (undefined :: 'a grp) \<Longrightarrow> cg.cmult (undefined :: 'a grp) (x::'a) y = z");
\<close>

text \<open>A lambda in a structure is a copy (re-review of batch 2): a placeholder inside it lies in the
  term, so it is decided and replaced with the rest.\<close>

ML \<open>
val ([_, _, _], ctxt) =
  Proof_Context.add_fixes
   [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn),
    (\<^binding>\<open>h\<close>, SOME \<^typ>\<open>nat set \<Rightarrow> 'a grp\<close>, NoSyn),
    (\<^binding>\<open>G2\<close>, SOME \<^typ>\<open>'b grp\<close>, NoSyn)] \<^context>;
val _ = check "a lambda in the structure of a mark, its use decided by type"
  (Syntax.read_prop ctxt
    "cg (h {x. pick\<^bsub>G\<^esub> (x::nat) = x}) \<lbrakk>structure\<rbrakk> \<Longrightarrow> cg G2 \<lbrakk>structure\<rbrakk> \<Longrightarrow> (a::'a) \<odot> b = c" aconv
   Syntax.read_prop ctxt
    "cg (h {x. ng.pick G (x::nat) = x}) \<Longrightarrow> cg G2 \<Longrightarrow> cg.cmult (h {x. ng.pick G (x::nat) = x}) (a::'a) b = c");
val _ = check "a lambda in the structure of a placeholder"
  (reads ctxt "pick\<^bsub>h {x. pick\<^bsub>G\<^esub> (x::nat) = x}\<^esub> (n::nat)"
    "ng.pick (h {x. ng.pick G (x::nat) = x}) (n::nat)");
\<close>

ML \<open>
val ([_], ctxt) = Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn)] \<^context>;
(*one concept binds a key in two theories that do not import each other (6.12 (6))*)
val _ = check "one concept binds it in both theories"
  (message (fn () => Syntax.read_term ctxt "x \<bowtie>\<^bsub>G\<^esub> y") = SOME (cat_lines
    ["Ambiguous notation \"\<bowtie>\<^bsub>G\<^esub>\": concept \"grp\" binds it in the theories \"Explicit_Lib1\" and \"Explicit_Lib2\"",
     "Candidates:",
     "  grp.gm1  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "  grp.gm2  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "Please write one of the above terms"]));
(*two meanings that fit every completion of the type: the ambiguity, not a request for a type
  that cannot help (the final check at the base sort)*)
val _ = check "two meanings that fit every completion"
  (message (fn () => Syntax.read_term ctxt "idf\<^bsub>G\<^esub> y") = SOME (cat_lines
    ["Ambiguous name \"idf\<^bsub>G\<^esub>\"",
     "Candidates:",
     "  idf\<^bsub>cg G\<^esub>  : ?'a \<Rightarrow> ?'a",
     "  idf\<^bsub>ng G\<^esub>  : ?'a \<Rightarrow> ?'a",
     "Please write one of the above terms"]));
(*a name by type with the operand's type open: an error, not a reading (R2.4 dropped)*)
val _ = check "pick, the operand's type open"
  (message (fn () => Syntax.read_term ctxt "pick\<^bsub>G\<^esub> y") = SOME (cat_lines
    ["Ambiguous name \"pick\<^bsub>G\<^esub>\"",
     "Candidates:",
     "  cg.pick G  : 'a \<Rightarrow> 'a",
     "  ng.pick G  : ?'a \<Rightarrow> ?'a",
     "Please annotate \"pick\" with its type"]));
\<close>

lemma fixes G :: "'a grp" assumes "cg G" (structure) and "ng G" (structure) shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    (*one structure marked by two concepts that bind the key to different terms (R1)*)
    val _ = check "two concepts on one structure, written without a structure"
      (message (fn () => Syntax.read_term ctxt "x \<odot> y") = SOME (cat_lines
        ["Ambiguous notation \"\<odot>\"",
         "Candidates:",
         "  cmult  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
         "  nmult  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
         "Please write one of the above terms"]));
    (*a name without a structure: the type decides, as with a structure (R2.4 dropped, its test 6)*)
    val _ = check "two concepts on one structure: pick n" (reads ctxt "pick (n::nat)" "ng.pick G (n::nat)");
    val pick_x = message (fn () => Syntax.read_term ctxt "pick (x::'a)");
    val _ = check ("two concepts on one structure: pick x, got " ^ the_default "(none)" pick_x)
      (pick_x = SOME (cat_lines
        ["Ambiguous name \"pick\"",
         "Candidates:",
         "  pick\<^bsub>cg G\<^esub>  : 'a \<Rightarrow> 'a",
         "  pick\<^bsub>ng G\<^esub>  : 'a \<Rightarrow> 'a",
         "Please write one of the above terms"]));
  \<close>
  show True ..
qed

lemma fixes G :: "'a grp" assumes "cg G" (structure) shows True
proof -
  ML_val \<open>
    (*under a mark by a refinement, the entries of the concept that binds the key in both
      theories (6.12 (6))*)
    val _ = check "under a mark cg G: grp binds it in both theories"
      (case message (fn () => Syntax.read_term \<^context> "x \<bowtie> y") of
        SOME m =>
          String.isPrefix
            "Ambiguous notation \"\<bowtie>\": concept \"grp\" binds it in the theories \"Explicit_Lib1\" and \"Explicit_Lib2\"" m
      | NONE => false);
  \<close>
  show True ..
qed

ML \<open>
val ([_], ctxt) = Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn)] \<^context>;
(*one concept binds a name in both theories at types that are no instances of each other: the
  candidate lines are printed at the type of the occurrence, so they tell the two apart*)
val _ = check "one concept binds a name in both theories, the lines apart"
  (message (fn () => Syntax.read_term ctxt "bar\<^bsub>G\<^esub> (n::nat) (m::nat) = (k::nat)") = SOME (cat_lines
    ["Ambiguous name \"bar\<^bsub>G\<^esub>\": concept \"grp\" binds it in the theories \"Explicit_Lib1\" and \"Explicit_Lib2\"",
     "Candidates:",
     "  Explicit_Lib1.grp.bar G  : nat \<Rightarrow> nat \<Rightarrow> nat",
     "  Explicit_Lib2.grp.bar G  : nat \<Rightarrow> nat \<Rightarrow> nat",
     "Please write one of the above terms"]));
(*the same at types one of which is an instance of the other: no order between them, as two
  entries of one name in one table are a conflict that no command wrote (6.16; the owner
  2026-12-11); where only one fits, it is read*)
val _ = check "one concept binds a name in both theories at nested types: both fit"
  (message (fn () => Syntax.read_term ctxt "foo\<^bsub>G\<^esub> (n::nat) = k") = SOME (cat_lines
    ["Ambiguous name \"foo\<^bsub>G\<^esub>\": concept \"grp\" binds it in the theories \"Explicit_Lib1\" and \"Explicit_Lib2\"",
     "Candidates:",
     "  Explicit_Lib1.grp.foo G  : nat \<Rightarrow> nat",
     "  Explicit_Lib2.grp.foo G  : nat \<Rightarrow> nat",
     "Please write one of the above terms"]));
val _ = check "the same, only one fits"
  (reads ctxt "foo\<^bsub>G\<^esub> (x::'a) = y" "Explicit_Lib1.grp.foo G (x::'a) = y");
\<close>

text \<open>One concept binds a key in three theories that do not import each other (12.2): the first
  line names them all, in the order of the candidate lines; two of them, "both"; only those
  that give a candidate line, which the table alone does not tell.  The theories are made here,
  each beside the others on this one; each binds \<open>\<bowtie>\<close> and the name trio again.\<close>

ML \<open>
(*a theory with parents, made here and ended (Item_Rules/Items_Base.thy)*)
fun child name parents f = Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));
fun entry_of c =
  the (find_first (fn e => (case head_of (#term e) of Const (c', _) => c' = c | _ => false))
    (Concept_Notation.table \<^theory> \<^const_name>\<open>grp\<close>));
val bowtie = #key (entry_of \<^const_name>\<open>grp.gm1\<close>);
val gm1 = #term (entry_of \<^const_name>\<open>grp.gm1\<close>);
val gm2 = #term (entry_of \<^const_name>\<open>grp.gm2\<close>);
fun undefined_at T = Const (\<^const_name>\<open>undefined\<close>, T);
fun again key term = Concept_Notation.declare_own {concept = \<^const_name>\<open>grp\<close>, key = key, term = term};
(*trio in Mine at a type that the reading of trio below excludes*)
val [mine, other, third] =
  [("Mine", gm1, undefined_at \<^typ>\<open>nat \<Rightarrow> nat\<close>),
   ("Other", gm2, gm1),
   ("Third", undefined_at (fastype_of gm1), gm2)]
  |> map (fn (name, t, u) => child name [\<^theory>] (again bowtie t #> again "trio" u));
fun message_in thy s =
  let
    val ([_], ctxt) =
      Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn)]
        (Proof_Context.init_global thy);
  in message (fn () => Syntax.read_term ctxt s) end;
val three = child "Three" [mine, other, third] I;
val three_bowtie = message_in three "x \<bowtie>\<^bsub>G\<^esub> y";
val _ = check ("one concept binds it in three theories, got " ^ the_default "(none)" three_bowtie)
  (three_bowtie = SOME (cat_lines
    ["Ambiguous notation \"\<bowtie>\<^bsub>G\<^esub>\": concept \"grp\" binds it in the theories \"Mine\", \"Other\" and \"Third\"",
     "Candidates:",
     "  grp.gm1    : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "  grp.gm2    : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "  undefined  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "Please write one of the above terms"]));
(*Mine binds trio too, but gives no candidate line*)
val three_trio = message_in three "trio\<^bsub>G\<^esub> (x::'a) (y::'a) = (z::'a)";
val _ = check ("the theories of the candidate lines alone, got " ^ the_default "(none)" three_trio)
  (three_trio = SOME (cat_lines
    ["Ambiguous name \"trio\<^bsub>G\<^esub>\": concept \"grp\" binds it in the theories \"Other\" and \"Third\"",
     "Candidates:",
     "  grp.gm1  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "  grp.gm2  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "Please write one of the above terms"]));
val two_bowtie = message_in (child "Two" [mine, other] I) "x \<bowtie>\<^bsub>G\<^esub> y";
val _ = check ("one concept binds it in two of them, got " ^ the_default "(none)" two_bowtie)
  (two_bowtie = SOME (cat_lines
    ["Ambiguous notation \"\<bowtie>\<^bsub>G\<^esub>\": concept \"grp\" binds it in the theories \"Mine\" and \"Other\"",
     "Candidates:",
     "  grp.gm1  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "  grp.gm2  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "Please write one of the above terms"]));
\<close>

text \<open>A variable bound to a term, in a written structure, reads as that term written out there
  (fable/bound_structure.md 5); by type alone \<open>\<odot>\<^bsub>G\<^esub>\<close> is ambiguous.\<close>

lemma fixes G H :: "'a grp" assumes "cg G" (structure) shows True
proof -
  let ?S = "G" and ?i = "\<lambda>K :: 'a grp. K"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "a bound variable as the structure of a stored mark"
      (reads ctxt "x \<odot>\<^bsub>?S\<^esub> y" "cg.cmult G x y");
    val _ = check "a bound variable applied to an argument"
      (reads ctxt "x \<odot>\<^bsub>?i G\<^esub> y" "cg.cmult G x y");
  \<close>
  let ?S = "H"
  ML_val \<open>
    val ctxt = \<^context>;
    val bound = message (fn () => Syntax.read_term ctxt "x \<odot>\<^bsub>?S\<^esub> y");
    val _ = check ("a later binding: the message of its term, got " ^ the_default "(none)" bound)
      (is_some bound andalso bound = message (fn () => Syntax.read_term ctxt "x \<odot>\<^bsub>H\<^esub> y"));
  \<close>
  show True ..
qed

lemma fixes G :: "'a grp" assumes "cg (THE K. G = K)" (structure) shows True
proof -
  let ?S = "THE K. G = K"
  ML_val \<open>
    val _ = check "a bound term with an eta-redex: as the subscript written out"
      (reads \<^context> "x \<odot>\<^bsub>?S\<^esub> y" "x \<odot>\<^bsub>THE K. G = K\<^esub> y");
    val _ = check "contract the entry, not the written structure"
      (reads \<^context> "x \<odot>\<^bsub>?S\<^esub> y" "cg.cmult (THE K. G = K) x y");
  \<close>
  show True ..
qed

notepad
begin
  fix G :: "'a grp"
  let ?S = "G" and ?B = "cg G"
  ML_val \<open>
    val ctxt = \<^context>;
    fun reads_prop s e = Syntax.read_prop ctxt s aconv Syntax.read_prop ctxt e;
    val _ = check "a mark and a subscript on a bound variable in one statement"
      (reads_prop "cg ?S \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<odot>\<^bsub>?S\<^esub> y = z" "cg G \<Longrightarrow> cg.cmult G x y = z");
    val _ = check "a mark alone on a bound variable"
      (reads_prop "cg ?S \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<odot>\<^bsub>G\<^esub> y = z" "cg G \<Longrightarrow> cg.cmult G x y = z");
    val _ = check "a bound variable in a compound subscript"
      (reads_prop "cg (id G) \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<odot>\<^bsub>id ?S\<^esub> y = z"
        "cg (id G) \<Longrightarrow> cg.cmult (id G) x y = z");
    val _ = check "a marked bound variable"
      (reads_prop "?B \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<odot> y = z" "cg G \<Longrightarrow> cg.cmult G x y = z");
    val _ = check "a bound variable in an annotation"
      (reads ctxt "(x::'a) \<odot>\<^bsub>G\<^esub> y \<lbrakk>structure: cg ?S\<rbrakk>" "cg.cmult G (x::'a) y");
    val _ = check "a bound variable in a bracket"
      (reads (Proof_Context.read_bracket [("?S", SOME "'a cg")] ctxt) "x \<odot>\<^bsub>G\<^esub> y" "cg.cmult G x y");
    val _ = check "in a pattern the variable stays"
      (Term.exists_subterm (fn Var (("S", 0), _) => true | _ => false)
        (Proof_Context.read_term_pattern ctxt "x \<odot>\<^bsub>cg ?S\<^esub> y"));
  \<close>
end

ML \<open>
(*b, of unknown type where it is written, is typed outside the concepts before the placeholder,
  whose candidates are both on 'a grp, is applied to it: the type error prints the occurrence as
  written*)
val typed_outside = message (fn () => Syntax.read_term \<^context> "b = (0::nat) \<and> x \<odot>\<^bsub>b\<^esub> y = z");
val _ = check ("a structure typed outside the concepts: Isabelle's type error, got " ^
    the_default "(none)" typed_outside)
  (typed_outside = SOME (cat_lines
    ["Type unification failed: No type arity nat :: concept",
     "",
     "Type error in application: incompatible operand type",
     "",
     "Operator:  (\<odot>\<^bsub>b\<^esub>) :: ??'a \<Rightarrow> ??'b \<Rightarrow> ??'c \<Rightarrow> ??'b",
     "Operand:   b :: nat"] ^ "\n"));
\<close>

end
