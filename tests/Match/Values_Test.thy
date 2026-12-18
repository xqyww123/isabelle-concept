(*The table of values (Concept_Type.values_headed_by): what an instance and the header of a concept
  put into it, read to the end; the equations of rewrites; what is left out; the order, and a
  merge.  And the selector Simpset as one value (Concept_Type.selector_simpset_of), by which a
  caller knows that copies made before still stand*)
theory Values_Test
  imports Merge_A Merge_B
begin

section \<open>The fields of instances\<close>

text \<open>A family, each member for itself: the part of int.group that is int.monoid, and int.monoid.
  The component of zr: its field mult is read through ring.plus zr to the end.  The values that
  are abstractions, by their bodies: that of dbl at int.monoid, an equation of rewrites, and that
  of mult at lam\<close>

ML \<open>
val values = Test.check_values \<^theory>;

val _ = values \<^const_name>\<open>plus\<close>
 [("monoid.mult (group.monoid int.group) = (+)", "!"),
  ("monoid.mult int.monoid = (+)", "!"),
  ("dbl int.monoid ?x = ?x + ?x", "!"),
  ("monoid.mult (lam ?e) ?x ?y = ?x + ?y + 1", "!"),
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

text \<open>The same field of a parameter; a value that begins with a pattern; UNIV.  The value of one
  at lam, a parameter, has no constant\<close>

ML \<open>
val _ = values \<^const_name>\<open>monoid.mult\<close> [];
val _ = values \<^const_name>\<open>case_prod\<close> [];
val _ = values \<^const_name>\<open>Pair\<close> [("monoid.one prd = (0, 0)", "!")];
val _ = values \<^const_name>\<open>top\<close> [];
\<close>


section \<open>Values that are abstractions\<close>

text \<open>A value \<lambda>xs. b by its body b, with a schematic variable in place of each x, the outermost
  first, as the mult of lam above; also of an equation of rewrites, as pow scale n x = int n * x,
  whose value is \<lambda>n. (*) (int n) once contracted.  The body of dbl at int.monoid as the table
  has it.  A value whose body has a variable at its head is left out: the mult of cmp, which has
  Suc inside\<close>

concept_instance cmp: "(nat \<Rightarrow> nat) monoid"
  where carrier = UNIV (transparent)  mult = "\<lambda>f g x. f (Suc (g x))" (transparent)  one = id (transparent)
  sorry

ML \<open>
val values = Test.check_values \<^theory>;
val _ = values \<^const_name>\<open>times\<close>
 [("monoid.mult looping = (*)", "!"),
  ("pow scale ?n = (*) (int ?n)", "!"),
  ("monoid.mult (ring.monoid zr) = (*)", "!")];
val _ =
  let
    val ctxt = \<^context>;
    val [{value, bound, ...}] =
      Concept_Type.values_headed_by \<^theory> \<^const_name>\<open>plus\<close>
      |> filter (fn {const, ...} => dest_Const_name const = \<^const_name>\<open>dbl\<close>);
  in
    Test.check "the body of dbl at int.monoid, and its variable"
      (value aconv Test.term ctxt "?x + (?x :: int)" andalso
        bound = [Test.term ctxt "?x :: int"])
  end;
val _ = values \<^const_name>\<open>Suc\<close> [];
val _ = values \<^const_name>\<open>id\<close> [("monoid.one cmp = id", "!")];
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


section \<open>Clauses that are not transparent\<close>

text \<open>A leaf that does not unfold gives no value, neither where it is read as it stands nor where a
  header maps a field to it.  zu: a monoid no clause of which is transparent; zv: one whose clause
  one is; zur: a ring whose clause zero alone is, its fields read also through ring.add\<close>

consts um :: "int \<Rightarrow> int \<Rightarrow> int"  uo :: int  up :: "int \<Rightarrow> int \<Rightarrow> int"  uz :: int
  un :: "int \<Rightarrow> int"

setup \<open>fn thy =>
  let
    fun path p = map (rpair Position.none) (space_explode "." p);
    fun def n concept wh thy =
      Concept_Type.define_instance (Proof_Context.init_global thy)
        {family = NONE, name = Binding.name n, define = true, concept = ([\<^typ>\<open>int\<close>], concept),
         params = [], where_ = Concept_Type.Clauses (map (apsnd (apfst path)) wh), premises = []}
        thy
      |> snd;
    val monoid = [("carrier", "UNIV"), ("mult", "um"), ("one", "uo")];
  in
    thy
    |> def "zu" \<^type_name>\<open>monoid\<close> (map (pair false) monoid)
    |> def "zv" \<^type_name>\<open>monoid\<close> (map (fn c => (fst c = "one", c)) monoid)
    |> def "zur" \<^type_name>\<open>ring\<close>
      (map (fn c => (fst c = "zero", c))
        (monoid @ [("plus", "up"), ("zero", "uz"), ("neg", "un")]))
  end\<close>

ML \<open>
val values = Test.check_values \<^theory>;
val _ = values \<^const_name>\<open>um\<close> [];
val _ = values \<^const_name>\<open>uo\<close> [("monoid.one zv = uo", "!")];
val _ = values \<^const_name>\<open>up\<close> [];
val _ = values \<^const_name>\<open>un\<close> [];
val _ =
  values \<^const_name>\<open>uz\<close>
    [("ring.zero zur = uz", "!"), ("monoid.one (group.monoid (ring.add zur)) = uz", "!")];
(*the reads of the header on zur are not among the values of the fields of the concept*)
val _ = values \<^const_name>\<open>ring.plus\<close>
 [("monoid.mult (group.monoid (ring.add (pair_of.left ?S))) = ring.plus (pair_of.left ?S)", "?"),
  ("monoid.mult (group.monoid (ring.add ?S)) = ring.plus ?S", "?")];
\<close>


section \<open>The selector Simpset as one value\<close>

declare [[ML_print_depth = 0]]

ML \<open>
val simpset = Concept_Type.selector_simpset_of o Proof_Context.init_global;
val simpset0 = simpset \<^theory>;
\<close>

concept_instance v1: monoid
  where carrier = "UNIV :: q set" (transparent)  mult = qm (transparent)  one = q1 (transparent)
  sorry

ML \<open>
val _ =
  Test.check "an instance without rewrites leaves the selector Simpset the same value"
    (pointer_eq (simpset0, simpset \<^theory>));
\<close>

concept_instance v2: monoid
  where carrier = "UNIV :: q set" (transparent)  mult = qm (transparent)  one = q1 (transparent)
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
