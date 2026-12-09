theory Concept
  imports Main Performant_Isabelle_ML.Performant_Isabelle_ML
  keywords "concept" :: thy_decl_block
    and "concept_instance" :: thy_goal_defn
    and "concept_family" :: thy_decl
    and "print_instances_of_concept" "print_instances_of_family" :: diag
    and "import_concept" :: thy_decl
    and "use_concept" :: prf_goal % "proof"
begin

text \<open>The predicate of all concept types: it reads the hidden field of a structure.  Every type
  of a concept is an instance of this class.\<close>

class "concept" =
  fixes "concept" :: "'a \<Rightarrow> bool"

setup \<open>Concept.add_predicate \<^const_name>\<open>concept\<close> \<^const_name>\<open>concept\<close>\<close>

ML_file \<open>undetermined_types.ML\<close>
ML_file \<open>concept_type.ML\<close>
ML_file \<open>rule_attributes.ML\<close>
ML_file \<open>concept_package.ML\<close>
ML_file \<open>forward_loop_detection.ML\<close>
ML_file \<open>concept_reasoner.ML\<close>
ML_file \<open>concept_search.ML\<close>
ML_file \<open>concept_fact.ML\<close>
ML_file \<open>concept_instance.ML\<close>
ML_file \<open>concept_import.ML\<close>
ML_file \<open>concept_type_notation_table.ML\<close>
ML_file \<open>concept_type_notation.ML\<close>

text \<open>An implication and a bounded quantification at the head of a conclusion are opened by
  extraction rules: what they add as a premise stays on what is taken out.\<close>

declare mp [concept_extraction] and bspec [concept_extraction]

end
