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

text \<open>A member reached along two imports is one member, with its own constant or without one:
  the two theories merge, and the name means that member in the merged theory.\<close>

ML \<open>
  val thy = \<^theory>;
  fun child name = Theory.end_theory (Theory.begin_theory (name, Position.none) [thy]);
  val merged = Theory.begin_theory ("M", Position.none) [child "A", child "B"];
  fun head thy name = Option.map #head (Concept_Type.get_member thy name);
  val _ = \<^assert> (head merged "z.group" = SOME (Concept_Type.Own \<^const_name>\<open>z.group\<close>));
  val _ =
    \<^assert> (head merged "z.comm_group" =
      SOME (Concept_Type.Continued \<^const_name>\<open>z.group\<close>));
  val _ = \<^assert> (map #1 (Concept_Type.members merged) = map #1 (Concept_Type.members thy));
\<close>

end
