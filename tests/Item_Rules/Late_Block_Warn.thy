(*Test 11 of the plan of part c (32.7 of CONCEPT_DESIGN_B_REASONING.md): the limit line of a
  layer's completion is printed on the declaration in the block.  Lf, registered in a block of cg
  at the limit 5, begins at cg \<S> the chain of FCS \<S>, which only the limit ends.  The same
  declaration is run at the theory and in the block; in the block one more limit line is printed.
  A rule that the theory has completed is not walked for again: on a theory with cg zw, Lf
  declared twice prints the limit line of its walk once.  The commands run inside one ML command,
  whose thread alone the warnings are taken from*)
theory Late_Block_Warn
  imports Late_FG_World
begin

ML \<open>S1.start \<^theory>\<close>

declare hc [concept_intro]
setup \<open>S1.feed (Concept_Reasoner.Concept_Definition "fc_eq") @{thms dfc}\<close>

ML \<open>
local
  val line = "concept extraction stopped at its limit (concept_extraction_limit = 5)";
  val me = Isabelle_Thread.self ();
  val taken = Synchronized.var "Late_Block_Warn.taken" (NONE: string list option);
  val _ =
    let val pass = ! Private_Output.warning_fn in
      Private_Output.warning_fn := (fn ss =>
        (if Isabelle_Thread.equal (Isabelle_Thread.self (), me) then
          Synchronized.change taken (Option.map (cons (implode ss)))
         else ();
         pass ss))
    end;
  (*the limit lines that the commands of text print on the theory; one that fails is an error*)
  fun limit_lines text =
    let
      val thy = \<^theory>;
      val trs =
        Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text;
      fun run [] _ = ()
        | run (tr :: trs) st =
            (case Toplevel.command_errors tr st of
              ([], SOME st') => run trs st'
            | _ => error ("Late_Block_Warn: a command failed in " ^ quote text));
      val _ = Synchronized.change taken (K (SOME []));
      val _ = run trs (Toplevel.make_state (SOME (Context.Theory thy)));
      val ws = the (Synchronized.change_result taken (fn ws => (ws, NONE)));
    in length (filter (String.isSubstring line o Protocol_Message.clean_output) ws) end;
  val at_theory = limit_lines
    "declare [[concept_extraction_limit = 5]]\ndeclare Lf [concept_intro]";
  val in_block = limit_lines
    "declare [[concept_extraction_limit = 5]]\ncontext cg\nbegin\ndeclare Lf [concept_intro]\nend";
  val zw = "axiomatization zw :: \"int group\" where cg_zw: \"cg zw\"\ndeclare cg_zw [concept_intro]\n" ^
    "declare [[concept_extraction_limit = 5]]\ndeclare Lf [concept_intro]";
  val once_ = limit_lines zw;
  val twice = limit_lines (zw ^ "\ndeclare Lf [concept_intro]");
in
  val _ = S1.pass \<^theory> (in_block = at_theory + 1)
    ["Block warning", "limit lines at the theory " ^ string_of_int at_theory,
     "in a block of cg " ^ string_of_int in_block];
  val _ = S1.pass \<^theory> (once_ >= 1 andalso twice = once_)
    ["Declared twice", "limit lines with Lf declared once " ^ string_of_int once_,
     "twice " ^ string_of_int twice];
end
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
