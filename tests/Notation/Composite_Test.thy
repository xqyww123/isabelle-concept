theory Composite_Test
  imports Concept.Concept
begin

text \<open>Composite names (design D 7.3): expanded as the first action of reading, folded as the last
  step of printing.  ct3 owns no type: the chains of ct5 are ct5.ct4, ct5.ct3 (two views) and
  ct5.ct1 (three).  The key \<open>\<spadesuit>\<close> is ct2's on elements and ct3's own on sets; ct6
  has a c1 of its own, on lists.  Every
  failed check fails the build.\<close>

concept 'a ct1 = c1 :: "'a set"
concept 'a ct2 = "'a ct1" + c2 :: 'a
concept 'a ct3 = "'a ct2"
concept 'a ct4 = "'a ct3" + c4 :: 'a
concept 'a ct5 = "'a ct4" + c5 :: 'a
concept 'a ct6 = c1 :: "'a list"

context ct2 begin
notation c2 (\<open>\<spadesuit>\<close>)
end

context ct3 begin
definition e3 :: "'a set" (\<open>\<spadesuit>\<close>) where "e3 = c1"
end

ML \<open>
fun check name b = if b then () else error ("Composite_Test: failed: " ^ name);
fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));
fun has sub s = String.isSubstring sub s;
val ctxt = \<^context>;
fun print c t = Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term c) t);
fun prints name c t expected =
  let val got = print c t in check (name ^ ": " ^ quote got) (got = expected) end;
val read = Syntax.read_term ctxt;
val chain = read "ct2.ct1 (ct4.ct3 (ct5.ct4 (S :: 'a ct5)))";
val show_all = Config.put Concept_View_Step.show_concepts true ctxt;

(*the messages, kept in a file to be read*)
val messages_file = \<^master_dir> + \<^path>\<open>composite_test.out\<close>;
val _ = File.write messages_file "";
fun keep label msg = File.append messages_file ("== " ^ label ^ "\n" ^ the_default "(none)" msg ^ "\n\n");
\<close>


section \<open>Printing\<close>

ML \<open>
(*a hidden view ends a chain*)
val _ = prints "the middle view hidden" ctxt chain "ct2.ct1 (ct5.ct4 S)";
(*every view shown: the chain prints as the longest composite name, in the whole term*)
val _ = prints "three views" show_all chain "ct5.ct1 S";
val _ = prints "two views" show_all (read "ct4.ct3 (ct5.ct4 (S :: 'a ct5))") "ct5.ct3 S";
val _ = prints "under a binder" show_all
  (read "\<lambda>S :: 'a ct5. g (ct2.ct1 (ct4.ct3 (ct5.ct4 S))) S") "\<lambda>S. g (ct5.ct1 S) S";
(*over the bound variable alone: the name unapplied, as printing contracts eta*)
val _ = prints "the name unapplied" show_all (read "\<lambda>S :: 'a ct5. ct2.ct1 (ct4.ct3 (ct5.ct4 S))")
  "ct5.ct1";
val _ = prints "as an argument" show_all (read "f (ct2.ct1 (ct4.ct3 (ct5.ct4 (S :: 'a ct5))))")
  "f (ct5.ct1 S)";
(*a term that zone D's folding prints with a subscript, which is not a typed term: the fold looks
  at each chain*)
val mixed =
  print show_all
    (read "x \<in> ct1.c1 (ct2.ct1 (ct4.ct3 (ct5.ct4 (S :: 'a ct5)))) \<and> P (ct2.ct1 (ct4.ct3 (ct5.ct4 S)))");
val _ = keep "a subscript and a chain, every view shown" (SOME mixed);
val _ = check ("a subscript and a chain: " ^ quote mixed) (has "P (ct5.ct1 S)" mixed);
(*every view shown, the subscript leaves none out: its chain prints as the composite name (8.6)*)
val _ = check ("the subscript, every view shown: " ^ quote mixed) (has "c1\<^bsub>ct5.ct1 S\<^esub>" mixed);
(*not where abbreviations do not print, nor in abbreviation mode*)
val _ = prints "show_abbrevs off" (Config.put Proof_Context.show_abbrevs false show_all) chain
  "ct2.ct1 (ct4.ct3 (ct5.ct4 S))";
val _ = prints "abbreviation mode" (Proof_Context.set_mode Proof_Context.mode_abbrev show_all) chain
  "ct2.ct1 (ct4.ct3 (ct5.ct4 S))";
(*a composite name alone, with no view and no head of a row: printing's own output, printed as it
  is*)
val _ = prints "a composite name alone" ctxt
  (Const (Sign.full_name \<^theory> (Binding.name "ct5") ^ ".ct1", \<^typ>\<open>'a ct5 \<Rightarrow> 'a ct1\<close>) $
    Free ("S", \<^typ>\<open>'a ct5\<close>))
  "ct5.ct1 S";
\<close>


section \<open>Reading: structure terms are compared as written after the expansion\<close>

ML \<open>
(*One structure read by ct3 and its owner ct2: the owner's entries for the key block the
  refinement's (design 5.2), so the key reads as ct2's on elements and the set does not fit it.
  The mark on the composite name is on the same structure as the mark on its chain.*)
val one_structure = message (fn () => Syntax.read_prop ctxt
  "ct3 (ct4.ct3 (ct5.ct4 (S :: 'a ct5))) \<lbrakk>structure\<rbrakk> \<Longrightarrow> ct2 (ct5.ct3 S) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (A :: 'a set) = \<spadesuit>");
val _ = keep "two marks on one structure, written two ways" one_structure;
val _ = check ("two marks on one structure, written two ways: the owner's entry only: " ^
    the_default "(none)" one_structure)
  (case one_structure of SOME m => has "Operand:   \<spadesuit> :: 'a" m | NONE => false);
(*the control: on two structures the refinement's own entry is read through the first mark*)
val _ = check "two marks on two structures: the refinement's own entry"
  (Syntax.read_prop ctxt
    "ct3 (ct4.ct3 (ct5.ct4 (S :: 'a ct5))) \<lbrakk>structure\<rbrakk> \<Longrightarrow> ct2 (ct5.ct3 T) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (A :: 'a set) = \<spadesuit>"
   aconv
   Syntax.read_prop ctxt
    "ct3 (ct4.ct3 (ct5.ct4 (S :: 'a ct5))) \<Longrightarrow> ct2 (ct4.ct3 (ct5.ct4 T)) \<Longrightarrow> (A :: 'a set) = ct3.e3 (ct4.ct3 (ct5.ct4 S))");

(*a bracket's structure written as a composite name is expanded too: the source matches the term*)
val ([_], fixed) = Proof_Context.add_fixes [(\<^binding>\<open>S\<close>, SOME \<^typ>\<open>'a ct5\<close>, NoSyn)] ctxt;
val under = Proof_Context.read_bracket [("ct5.ct1 S", SOME "_ ct1")] fixed;
val in_c1 = Syntax.read_term fixed "x \<in> ct1.c1 (ct2.ct1 (ct4.ct3 (ct5.ct4 S)))";
val _ = check "a bracket on a composite name: reading" (Syntax.read_term under "x \<in> c1" aconv in_c1);
val _ = prints "a bracket on a composite name: printing" under in_c1 "x \<in> c1";
\<close>


section \<open>Messages: a structure written as a composite name is quoted as its chain of views\<close>

ML \<open>
fun no_c4 c = message (fn () => Syntax.read_term c "(x :: 'a) \<in> {c4\<^bsub>ct5.ct3 (S :: 'a ct5)\<^esub>}");
val _ = keep "no concept on the type of the structure provides c4" (no_c4 ctxt);
val _ = keep "the same, every view shown" (no_c4 show_all);
val _ = check ("the quoted structure, its chain of views: " ^ the_default "(none)" (no_c4 ctxt))
  (case no_c4 ctxt of SOME m => has "of \"ct4.ct3 (ct5.ct4 (S::'a ct5))\" provides" m | NONE => false);
(*S declared: the views are hidden as in a checked term on the same structure*)
val no_c4_fixed = message (fn () => Syntax.read_term fixed "(x :: 'a) \<in> {c4\<^bsub>ct5.ct3 S\<^esub>}");
val _ = keep "S declared" no_c4_fixed;
val _ = check ("the quoted structure, S declared: " ^ the_default "(none)" no_c4_fixed)
  (case no_c4_fixed of SOME m => has "of \"ct4.ct3 S\" provides" m | NONE => false);
val _ = prints "the checked structure, S declared" fixed (Syntax.read_term fixed "ct5.ct3 S") "ct4.ct3 S";

(*c1 of ct1 on the chain and c1 of ct6: neither fits nat*)
val no_fit = message (fn () => Syntax.read_prop show_all
  "ct1 (ct5.ct1 (S :: 'a ct5)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> ct6 (T :: 'b ct6) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (c1 :: nat) = 0");
val _ = keep "no candidate fits, every view shown" no_fit;
val _ = check ("a candidate line, every view shown: " ^ the_default "(none)" no_fit)
  (case no_fit of SOME m => has "ct1.c1 (ct5.ct1 S)" m | NONE => false);
\<close>

end
