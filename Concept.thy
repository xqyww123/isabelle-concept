theory Concept
  imports Template_Rules.Template_Rules Performant_Isabelle_ML.Performant_Isabelle_ML
  keywords "concept" :: thy_decl_block
    and "concept_instance" :: thy_goal_defn
    and "satisfies_concept_axioms" :: thy_goal
    and "concept_family" :: thy_decl
    and "print_instances_of_concept" "print_instances_of_family" "print_concept_notations"
      "print_concept" :: diag
    and "use_concept" :: prf_goal % "proof"
  abbrevs "=_{}" = "\<^sub>\<emptyset>"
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
ML_file \<open>concept_reasoner.ML\<close>
ML_file \<open>concept_search.ML\<close>
ML_file \<open>concept_fact.ML\<close>
ML_file \<open>concept_instance.ML\<close>
ML_file \<open>concept_import_cache.ML\<close>
ML_file \<open>concept_import.ML\<close>
ML_file \<open>concept_match.ML\<close>
ML_file \<open>concept_import_trigger.ML\<close>

text \<open>The structure that a symbol is written with: \<open>x \<otimes>\<^bsub>R\<^esub> y\<close>.  It is a nonterminal of its own,
  beside Isabelle's \<open>index\<close>.\<close>

nonterminal concept_index

syntax
  "_concept_noindex" :: concept_index  (\<open>\<close>)
  "_concept_index" :: "logic \<Rightarrow> concept_index"  (\<open>(\<open>unbreakable notation=\<open>index\<close>\<close>\<^bsub>_\<^esub>)\<close>)
  "_concept_original" :: concept_index  (\<open>(\<open>unbreakable notation=\<open>index\<close>\<close>\<^sub>\<emptyset>)\<close>)

text \<open>The structure that a name is written with: \<open>carrier\<^bsub>K\<^esub>\<close>.\<close>

open_bundle concept_name_subscript_syntax
begin

syntax
  "_concept_name_index" :: "id_position \<Rightarrow> logic \<Rightarrow> logic"
    (\<open>(\<open>unbreakable notation=\<open>index\<close>\<close>_\<^bsub>_\<^esub>)\<close> [1000, 0] 1000)

text \<open>\<open>inv\<^sub>\<emptyset>\<close> is \<open>CONST inv\<close>: two more productions of Pure's syntax constant behind \<open>CONST\<close>.\<close>

syntax
  "_context_const" :: "id_position \<Rightarrow> logic"
    (\<open>(\<open>unbreakable notation=\<open>index\<close>\<close>_\<^sub>\<emptyset>)\<close> [1000] 1000)
  "_context_const" :: "id_position \<Rightarrow> aprop"
    (\<open>(\<open>unbreakable notation=\<open>index\<close>\<close>_\<^sub>\<emptyset>)\<close> [1000] 1000)

end

text \<open>Marks of implicit structures written in a term (marks plan 3.4, 7.1): \<open>C K \<lbrakk>structure\<rbrakk>\<close>, and the
  annotation \<open>t \<lbrakk>structure: C K\<rbrakk>\<close>, which binds as a type constraint \<open>t :: T\<close> does.\<close>

notation Pure.implicit_structure (\<open>_ \<lbrakk>structure\<rbrakk>\<close> [999] 999)

setup \<open>
  Sign.syntax_global true Syntax.mode_default
   [(Lexicon.mark_const Proof_Context.implicit_structure_annotationN,
      Simple_Syntax.read_typ "logic \<Rightarrow> logic \<Rightarrow> logic",
      Mixfix (Input.string "_ \<lbrakk>structure: _\<rbrakk>", [4, 0], 3, Position.no_range)),
    (Lexicon.mark_const Proof_Context.implicit_structure_annotationN,
      Simple_Syntax.read_typ "prop' \<Rightarrow> logic \<Rightarrow> prop'",
      Mixfix (Input.string "_ \<lbrakk>structure: _\<rbrakk>", [4, 0], 3, Position.no_range))]
\<close>

text \<open>The printing marker of a hidden view: prints its second argument.\<close>

consts hidden_view :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b"

text \<open>The marker of the \<open>\<emptyset>\<close> index in a trigger: \<open>x \<otimes>\<^sub>\<emptyset> y\<close>.  Zone D's reading always replaces
  the trigger, so it never stays in a checked term.\<close>

consts concept_original :: 'a

text \<open>Only in printing, the marker in a trigger of an original constant that prints by its name.\<close>

consts concept_by_name :: "'a \<Rightarrow> 'a"

print_translation \<open>
  [(\<^const_syntax>\<open>hidden_view\<close>, fn _ => fn ts => (case ts of [_, t] => t | _ => raise Match))]
\<close>

ML_file \<open>view_step.ML\<close>
ML_file \<open>concept_notation.ML\<close>

setup \<open>Concept_Notation.setup\<close>

ML_file \<open>concept_print.ML\<close>

text \<open>An implication and a bounded quantification at the head of a conclusion are opened by
  extraction rules: what they add as a premise stays on what is taken out.\<close>

declare mp [concept_extraction] and bspec [concept_extraction]

text \<open>Membership in a set that is a bare parameter of an instance, as in the closure rules at a
  substructure, is too general for a declaration that import makes.\<close>

declare [[concept_import_too_general "_ \<in> ?bare_var_X"]]

text \<open>The record that Minilang requests as \<open>Concept.minilang\<close>, without depending on this
  session (INDEX 5.5).  A field whose type changes is registered under a new name.\<close>

ML \<open>
structure Concept_Minilang =
struct

val minilang =
 {extract_concepts = Concept_Reasoner.extract_concepts_for_minilang,
  import_facts = Concept_Import.import_facts,
  is_concept_fact = fn thy => is_some o Concept_Package.dest_fact thy,
  xOF = Rule_Attributes.xOF,
  concept_fact_tac =
    Concept_Fact.concept_fact_tac
      {instantiate = false, conditions = false, max_distance = NONE, warn_goal_limit = false}};

end;

val _ = Theory.setup @{provide_feature Concept.minilang = Concept_Minilang.minilang};

(*the record that the template rules package requests as Concept.template_rules
  (concept_functions.ML of session Template_Rules)*)
structure Concept_Template_Rules =
struct

val template_rules =
 {indexed_facts = Concept_Reasoner.take_indexed,
  post_processing = Concept_Fact.post_processing,
  fitting = Concept_Reasoner.fitting,
  block_of = fn ctxt =>
    (case Concept_Package.place_of ctxt of
      Concept_Package.In_Concept C => SOME ("concept", C)
    | Concept_Package.In_Instance x => SOME ("instance", x)
    | Concept_Package.Outside => NONE),
  open_block = fn (kind, name) => fn thy =>
    Named_Target.init_other []
      (Concept_Package.target
        ((if kind = "concept" then Concept_Package.concept_block
          else Concept_Instance.instance_block) thy name)) thy,
  coming_premises = Concept_Package.coming_premises,
  concept_positions = Concept.concept_positions};

end;

(*the package's completion at the beginning of a theory, which it leaves to concept where the
  record is (template_rules.ML of session Template_Rules): registered behind every function of
  concept in Theory.at_begin, so that the instances are made with what concept has at the first
  command of the theory; it makes them once, so one pass of those functions must complete
  concept's work there*)
val _ =
  Theory.setup
   (@{provide_feature Concept.template_rules = Concept_Template_Rules.template_rules} #>
    Theory.at_begin Template_Completion.complete_at_begin);
\<close>

end
