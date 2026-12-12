(*Helpers of the tests of the guard of Form.of_thm (6.4 of CONCEPT_DESIGN_B_REASONING.md): a
  theorem with premises is first brought into its form with nothing held.  Each test writes
  what it sees to NAME.out beside its theory; a check that fails fails the build*)
theory G_World
  imports Concept.Concept
begin

concept 'a carrier_struct = carrier :: "'a set"
concept 'a semigroup = "'a carrier_struct" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a monoid = "'a semigroup" + one :: 'a

ML \<open>
structure G =
struct
val clean = Protocol_Message.clean_output;
(*with Isabelle's own uncheck phase alone, so that the test sees the term, not a notation of it*)
fun show ctxt t = clean (Pretty.string_of
  (Syntax.unparse_term ctxt (singleton (Proof_Context.standard_term_uncheck ctxt) t)));
fun prop ctxt s = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s;
fun out thy =
  Path.append (Resources.master_directory thy) (Path.basic (Context.theory_base_name thy ^ ".out"));
fun start thy = File.write (out thy) "";
fun note thy s = File.append (out thy) (s ^ "\n");
(*what a test sees, written and checked against what it must be*)
fun expect thy observed expected =
  (note thy observed;
   if observed = expected then ()
   else error ("expected: " ^ expected ^ "\nobserved: " ^ observed));
fun fixed vars ctxt =
  #2 (Proof_Context.add_fixes
    (map (fn (x, T) => (Binding.name x, SOME (Syntax.read_typ ctxt T), NoSyn)) vars) ctxt);
(*the facts assumed and handed to the package*)
fun handed ctxt facts =
  let
    val (ths, ctxt') =
      fold_map (fn s => fn c =>
        let val ([th], c') = Assumption.add_assumes [Thm.cterm_of c (prop c s)] c
        in (th, c') end) facts ctxt;
  in Concept_Reasoner.extract_concepts ths ctxt' end;
(*the rules of the table under the keys of these goals, shown, sorted*)
fun entries ctxt goals =
  maps (fn s => Concept_Reasoner.entries_for ctxt (prop ctxt s)) goals
  |> map (fn {rule, ...}: Concept_Reasoner.entry => show ctxt (Thm.prop_of rule))
  |> distinct (op =) |> sort_strings |> space_implode " ; ";
end
\<close>

end
