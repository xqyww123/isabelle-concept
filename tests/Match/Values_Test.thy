(*The table of values (Concept_Type.values_headed_by): what an instance and the header of a concept
  put into it, read to the end; the equations of rewrites; what is left out; the order, and a
  merge.  And the selector Simpset as one value (Concept_Type.selector_simpset_of), by which a
  caller knows that copies made before still stand*)
theory Values_Test
  imports Merge_A Merge_B
begin

section \<open>The fields of instances\<close>

text \<open>A family, each member for itself: the part of int.group that is int.monoid, and int.monoid.
  The component of zr: its field mult is read through ring.plus zr to the end\<close>

ML \<open>
val values = Test.check_values \<^theory>;

val _ = values \<^const_name>\<open>plus\<close>
 [("monoid.mult (group.monoid int.group) = (+)", "!"),
  ("monoid.mult int.monoid = (+)", "!"),
  ("ring.plus zr = (+)", "!"),
  ("monoid.mult (group.monoid (ring.add zr)) = (+)", "!")];
\<close>

text \<open>a parameter; a condition; two values that fix one parameter each; a type variable\<close>

ML \<open>
val _ = values \<^const_name>\<open>gp\<close> [("monoid.mult (par ?k) = gp ?k", "!")];
val _ = values \<^const_name>\<open>cm\<close> [("monoid.mult (cnd ?n) = cm ?n", "!?")];
val _ = values \<^const_name>\<open>gb\<close> [("monoid.one (spread ?a ?b) = gb ?b", "!")];
val _ = values \<^const_name>\<open>append\<close> [("monoid.mult (lst :: 'a list monoid) = (@)", "!")];
\<close>

text \<open>a field that the header lets two parts share, on each; a value that the header computes\<close>

ML \<open>
val _ = values \<^const_name>\<open>qc\<close>
 [("monoid.carrier (ring.monoid (field.ring qf)) = qc", "!"),
  ("monoid.carrier (group.monoid (ring.add (field.ring qf))) = qc", "!")];
val _ = values \<^const_name>\<open>minus\<close>
 [("monoid.carrier (group.monoid (field.units ?S)) = " ^
    "monoid.carrier (ring.monoid (field.ring ?S)) - {ring.zero (field.ring ?S)}", "?"),
  ("monoid.carrier (group.monoid (field.units qf)) = qc - {q0}", "!")];
\<close>


section \<open>The components of concepts\<close>

text \<open>by the concept that declares the component, not by its descendants; also a component of a
  component; none for a field that two parts of the variable structure share\<close>

ML \<open>
val _ = values \<^const_name>\<open>ring.plus\<close>
 [("monoid.mult (group.monoid (ring.add (pair_of.left ?S))) = ring.plus (pair_of.left ?S)", "?"),
  ("monoid.mult (group.monoid (ring.add ?S)) = ring.plus ?S", "?")];
val _ = values \<^const_name>\<open>monoid.carrier\<close> [];
\<close>


section \<open>Equations of rewrites\<close>

ML \<open>
val _ = values \<^const_name>\<open>uminus\<close>
 [("group.inv int.group = uminus", "!"),
  ("m_inv int.group = uminus", "!"),
  ("ring.neg zr = uminus", "!"),
  ("group.inv (ring.add zr) = uminus", "!")];
val _ = values \<^const_name>\<open>npow\<close> [("pow int.monoid = npow", "!")];
val _ = values \<^const_name>\<open>cp\<close> [("pow (cnd ?n) = cp ?n", "!?")];
\<close>


section \<open>What is left out\<close>

text \<open>The same field of a parameter; a value that begins with a pattern; UNIV.  The abstractions
  that are the values of mult at lam and of dbl at int.monoid are not among the values with +
  above; the value of one at lam, a parameter, has no constant\<close>

ML \<open>
val _ = values \<^const_name>\<open>monoid.mult\<close> [];
val _ = values \<^const_name>\<open>case_prod\<close> [];
val _ = values \<^const_name>\<open>Pair\<close> [("monoid.one prd = (0, 0)", "!")];
val _ = values \<^const_name>\<open>top\<close> [];
\<close>


section \<open>After a merge\<close>

text \<open>the values of both theories, by the full names of what is declared\<close>

ML \<open>
val _ = values \<^const_name>\<open>qa\<close>
 [("ring.plus (field.ring qf) = qa", "!"),
  ("monoid.mult (group.monoid (ring.add (field.ring qf))) = qa", "!"),
  ("monoid.mult ma = qa", "!"),
  ("monoid.mult lb = qa", "!")];
val _ = values \<^const_name>\<open>qn\<close>
 [("ring.neg (field.ring qf) = qn", "!"),
  ("group.inv (ring.add (field.ring qf)) = qn", "!"),
  ("dbl lb = qn", "!")];
val _ = values \<^const_name>\<open>near.plus\<close>
 [("monoid.mult (near.add ?S) = near.plus ?S", "?")];
\<close>


section \<open>The selector Simpset as one value\<close>

declare [[ML_print_depth = 0]]

ML \<open>
val simpset = Concept_Type.selector_simpset_of o Proof_Context.init_global;
val simpset0 = simpset \<^theory>;
\<close>

concept_instance v1: monoid
  where carrier = "UNIV :: q set"  mult = qm  one = q1
  sorry

ML \<open>
val _ =
  Test.check "an instance without rewrites leaves the selector Simpset the same value"
    (pointer_eq (simpset0, simpset \<^theory>));
\<close>

concept_instance v2: monoid
  where carrier = "UNIV :: q set"  mult = qm  one = q1
  rewrites "dbl v2 = qr"
  sorry

ML \<open>
val with_rewrites = simpset \<^theory>;
val _ =
  Test.check "an instance with rewrites does not" (not (pointer_eq (simpset0, with_rewrites)));
\<close>

lemma loop_at_v1: "loop_at v1 = 1" sorry
declare loop_at_v1 [concept_import_simp]

ML \<open>
val with_rule = simpset \<^theory>;
val _ =
  Test.check "nor does a rule of concept_import_simp" (not (pointer_eq (with_rewrites, with_rule)));
\<close>

declare loop_at_v1 [concept_import_simp del]

ML \<open>
val _ =
  Test.check "nor the deletion of one" (not (pointer_eq (with_rule, simpset \<^theory>)));
\<close>

end
