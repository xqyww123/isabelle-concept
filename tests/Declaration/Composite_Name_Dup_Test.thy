theory Composite_Name_Dup_Test
  imports Composite_Name_Base
begin

text \<open>No two views on a major chain have one name, as no concept has the name of a concept on
  its major chain (CONCEPT_MAJOR_PARENT_NAME_PLAN.md 2, R4): declaring dup again on mid, whose
  chain has the dup of Composite_Name_Base, is refused\<close>

ML \<open>
  val thy = \<^theory>;
  fun header s =
    #1 (Scan.finite Token.stopper Concept_Package.header
      (filter Token.is_proper (Token.explode (Thy_Header.get_keywords thy) Position.none s)));
  val msg =
    (Concept_Package.declare (header "'a dup = \"'a mid\" + db :: 'a") thy; "no error")
    handle ERROR msg => Protocol_Message.clean_output msg;
  val _ =
    \<^assert> (msg =
      "You cannot name a concept as \"dup\" as this name is reserved for its dup part\n" ^
      "Please use a different name");
\<close>

end
