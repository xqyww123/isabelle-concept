(*the families of two theories that are imported together*)
theory Core_Test_Merge
  imports Core_Test3 Core_Test_Family
begin

text \<open>The families of both theories are families here.  A name that is a family already can be
  declared a family again: nothing is checked, though an instance has that name.\<close>

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (Concept_Instance.is_family thy "zr" andalso Concept_Instance.is_family thy "z");
  val _ = check (complaint thy "concept_family zr") "no error";
\<close>

end
