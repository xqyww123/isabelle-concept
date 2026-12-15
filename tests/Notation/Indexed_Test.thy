theory Indexed_Test
  imports Indexed_Lib Concept.Concept
begin

text \<open>A concept template takes the key of an indexed production: the production and its
  rules leave the grammar, and the constant is recorded (CONCEPT_D_INDEXED_SYNTAX_PLAN.md 3.3;
  notation plan 6.12 (4)).  Every failed check fails the build.\<close>

ML \<open>fun check name b = if b then () else error ("Indexed_Test: failed: " ^ name);\<close>

concept 'a mag = op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"

ML \<open>
(*before: Isabelle's indexed notation reads*)
val _ = check "the indexed notation before"
  (can (Syntax.read_term \<^context>) "x \<odot>\<^bsub>M\<^esub> y");
\<close>

setup \<open>fn thy =>
  let
    val term = #term (the (find_first (fn e: Concept_Notation.own => #key e = "op")
      (Concept_Notation.own_entries thy \<^const_name>\<open>mag\<close>)));
  in
    Concept_Notation.declare_notation {concept = \<^const_name>\<open>mag\<close>, name = "op", term = term,
      mixfix = Infixl (Input.string "\<odot>", 70, Position.no_range)} thy
  end\<close>

ML \<open>
val thy = \<^theory>;
val reg = the (Concept_Notation.registration thy "_infix_odot");
val _ = check "the indexed constant is recorded" (#indexed reg = [\<^const_name>\<open>mmul\<close>]);
val _ = check "no original constant" (null (#originals reg));
val indexed_target = Lexicon.mark_indexed (Lexicon.mark_const \<^const_name>\<open>mmul\<close>);
val _ = check "the indexed productions are gone"
  (null (#1 (Syntax.remove_xprods (fn Syntax_Ext.XProd (_, _, c, _) => c = indexed_target)
    (Sign.syntax_of thy))));
val _ = check "its rules are gone"
  (null (Syntax.parse_rules (Sign.syntax_of thy) indexed_target));
\<close>

context mag
begin
ML \<open>
val _ = check "the symbol is the concept's in its block"
  (Syntax.read_term \<^context> "x \<odot> y" aconv Syntax.read_term \<^context> "mag.op \<S> x y");
\<close>
end


section \<open>The displaced constant as a candidate (2.11)\<close>

text \<open>On Isabelle's default structure, after every implicit structure and before what the type
  has of its own; on a written structure of its type, by type, without (structure).  It prints
  as the symbol, with the structure where the default one is not it.\<close>

ML \<open>
fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));
fun print ctxt t = Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term ctxt) t);
\<close>

context mloc
begin
ML \<open>
val ctxt = \<^context>;
val mmul_M = Syntax.read_term ctxt "mmul M (x::'a) y";
val _ = check "the default structure of the library's locale"
  (Syntax.read_term ctxt "x \<odot> y" aconv mmul_M);
val _ = check "it prints as the symbol" (print ctxt mmul_M = "x \<odot> y");
val _ = check "a mark on the same element type comes first"
  (Syntax.read_prop ctxt "mag (N::'a mag) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<odot> y = z" aconv
    Syntax.read_prop ctxt "mag (N::'a mag) \<Longrightarrow> mag.op N x y = z");
val _ = check "a mark on another element type: the default structure where the type says so"
  (Syntax.read_prop ctxt "mag (N::'b mag) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<odot> y = z" aconv
    Syntax.read_prop ctxt "mag (N::'b mag) \<Longrightarrow> mmul M x y = z");
val ctxt_H = ctxt |> Proof_Context.add_fixes [(\<^binding>\<open>H\<close>, SOME \<^typ>\<open>'a mstruct\<close>, NoSyn)] |> #2;
val _ = check "another structure of the library's type prints with its structure"
  (print ctxt_H (Syntax.read_term ctxt_H "mmul H (x::'a) y") = "x \<odot>\<^bsub>H\<^esub> y");
val _ = check "both fit: ambiguous, the line of the default structure"
  (case message (fn () => Syntax.read_prop ctxt "mag (N::'b mag) \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<odot> y = z") of
    SOME msg =>
      String.isPrefix "Ambiguous notation" msg andalso
      String.isSubstring "(from the structure \"M\")" msg
  | NONE => false);
\<close>
end

ML \<open>
val ctxt = \<^context> |> Proof_Context.add_fixes [(\<^binding>\<open>H\<close>, SOME \<^typ>\<open>'a mstruct\<close>, NoSyn)] |> #2;
val mmul_H = Syntax.read_term ctxt "mmul H (x::'a) y";
val _ = check "a written structure of the library's type, by type"
  (Syntax.read_term ctxt "x \<odot>\<^bsub>H\<^esub> y" aconv mmul_H);
val _ = check "it prints with its structure" (print ctxt mmul_H = "x \<odot>\<^bsub>H\<^esub> y");
val _ = check "a written structure whose type is not known yet: the library's constant by type"
  (Syntax.read_term ctxt "x \<odot>\<^bsub>K\<^esub> y = mmul K x y" aconv
    Syntax.read_term ctxt "mmul K x y = mmul K x y");
val _ = check "without a structure nothing provides it"
  (is_some (message (fn () => Syntax.read_term ctxt "(x::'a) \<odot> y")));
\<close>

context mag
begin
ML \<open>
val ctxt = \<^context> |> Proof_Context.add_fixes [(\<^binding>\<open>H\<close>, SOME \<^typ>\<open>'a mstruct\<close>, NoSyn)] |> #2;
val _ = check "in a block, a written structure of the library's type"
  (Syntax.read_term ctxt "x \<odot>\<^bsub>H\<^esub> y" aconv Syntax.read_term ctxt "mmul H (x::'a) y");
\<close>
end

text \<open>A key that a constant of its own and a displaced indexed constant both had: the default
  structure comes before what the type has of its own.\<close>

concept 'a mag2 = op2 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + op3 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv2: "True"

ML \<open>
fun template name mixfix thy =
  let
    val term = #term (the (find_first (fn e: Concept_Notation.own => #key e = name)
      (Concept_Notation.own_entries thy \<^const_name>\<open>mag2\<close>)));
  in
    Concept_Notation.declare_notation
      {concept = \<^const_name>\<open>mag2\<close>, name = name, term = term, mixfix = mixfix} thy
  end;
\<close>

setup \<open>template "op2" (Infixl (Input.string "\<oplus>", 65, Position.no_range))\<close>

ML \<open>
val reg = the (Concept_Notation.registration \<^theory> "_infix_oplus");
val _ = check "the constant of its own and the indexed one"
  (#originals reg = [\<^const_name>\<open>pl\<close>] andalso #indexed reg = [\<^const_name>\<open>padd\<close>]);
\<close>

context ploc
begin
ML \<open>
val _ = check "the default structure before the constant of its own"
  (Syntax.read_term \<^context> "(x::'a) \<oplus> y" aconv Syntax.read_term \<^context> "padd P (x::'a) y");
\<close>
end

ML \<open>
val _ = check "without a default structure, the constant of its own"
  (Syntax.read_term \<^context> "(x::'a) \<oplus> y" aconv Syntax.read_term \<^context> "pl (x::'a) y");
\<close>

text \<open>A displaced indexed abbreviation.\<close>

setup \<open>template "op3" (Infixl (Input.string "\<oslash>", 70, Position.no_range))\<close>

context mloc
begin
ML \<open>
val ctxt = \<^context>;
val twice_M = Syntax.read_term ctxt "mtwice M (x::'a) y";
val _ = check "an indexed abbreviation on the default structure"
  (Syntax.read_term ctxt "x \<oslash> y" aconv twice_M);
val _ = check "it prints as the symbol" (print ctxt twice_M = "x \<oslash> y");
\<close>
end

ML \<open>
val ctxt = \<^context> |> Proof_Context.add_fixes [(\<^binding>\<open>H\<close>, SOME \<^typ>\<open>'a mstruct\<close>, NoSyn)] |> #2;
val _ = check "an indexed abbreviation on a written structure, by type"
  (Syntax.read_term ctxt "x \<oslash>\<^bsub>H\<^esub> y" aconv Syntax.read_term ctxt "mtwice H (x::'a) y");
\<close>

end
