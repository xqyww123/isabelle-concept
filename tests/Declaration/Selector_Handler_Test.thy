theory Selector_Handler_Test
  imports Abstraction_Test
begin

text \<open>A mksimps handler reaches the selector Simpset through map_selector_simpset only, and is then
  called on the premises that rewriting with the selector Simpset assumes.  Needs the
  Isabelle feature generic_mksimps.\<close>

ML \<open>
structure H =
struct
  (*a stand-in for the concept handler: it records the propositions it is offered and passes on*)
  val seen = Synchronized.var "seen" ([]: term list);
  val handler =
    Simplifier.make_mksimps_handler
     {patterns = [\<^prop>\<open>P::bool\<close>], priority = ~1, kept_by_clear_simpset = false,
      handler = fn _ => fn th => (Synchronized.change seen (cons (Thm.prop_of th)); NONE)};
  val add = Simplifier.add_mksimps_handler ("stand_in", handler);
  (*the propositions offered while conv rewrites ct in ctxt*)
  fun offered conv ctxt ct =
    (Synchronized.change seen (K []); conv ctxt ct; Synchronized.value seen);
  val by_simpset = offered Simplifier.rewrite;
  val by_selector_simpset = offered Concept_Type.selector_conv;
  val imp = \<^cterm>\<open>A \<longrightarrow> monoid.mult int.monoid = f\<close>;
  val A = \<^prop>\<open>A::bool\<close>;
end
\<close>

text \<open>in the simpset of the theory only: the selector Simpset does not have it\<close>
setup \<open>Simplifier.map_theory_simpset H.add\<close>
ML \<open>
  val _ = @{assert} (member (op aconv) (H.by_simpset \<^context> H.imp) H.A);
  val _ = @{assert} (null (H.by_selector_simpset \<^context> H.imp));
\<close>

text \<open>added through map_selector_simpset: called on the premise A, and after the handlers of HOL
  have split a conjunction, on each conjunct\<close>
setup \<open>Context.theory_map (Concept_Type.map_selector_simpset H.add)\<close>
ML \<open>
  val ctxt = \<^context>;
  val _ = @{assert} (member (op aconv) (H.by_selector_simpset ctxt H.imp) H.A);
  val props = H.by_selector_simpset ctxt \<^cterm>\<open>A \<and> B \<longrightarrow> monoid.mult int.monoid = f\<close>;
  val _ = @{assert} (subset (op aconv) ([H.A, \<^prop>\<open>B::bool\<close>], props));
\<close>

end
