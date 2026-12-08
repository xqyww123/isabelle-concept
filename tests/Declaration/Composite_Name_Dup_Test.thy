theory Composite_Name_Dup_Test
  imports Composite_Name_Base
begin

text \<open>A name that two views on the major chain have gets no composite name.  The chain of top
  is top.dup, dup.mid, mid.dup, where the second dup is that of Composite_Name_Base: the view
  top.dup stays, and only top.mid is a composite name\<close>

concept 'a dup = "'a mid" + db :: 'a
concept 'a top = "'a dup" + dt :: 'a

ML \<open>
  val thy = \<^theory>;
  fun full x = Sign.full_name thy (Binding.name x);
  val _ = \<^assert> (Concept_Type.reserved_view_names thy (full "top") = ["dup", "mid"]);
  val _ = \<^assert> (Concept_Type.reserved_view_names thy (full "dup") = ["mid", "dup"]);
  val composite = Concept_Type.is_composite_name thy;
  val _ = \<^assert> (composite (full "top" ^ ".mid") andalso not (composite (full "top" ^ ".dup")));
  val _ = \<^assert> (composite (full "dup" ^ ".dup"));
\<close>

end
