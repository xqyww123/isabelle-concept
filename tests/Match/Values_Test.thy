(*The table of values (Concept_Type.values_headed_by): what an instance and the header of a concept
  put into it, read to the end; the equations of rewrites; what is left out; the order, and a
  merge.  And the selector Simpset as one value (Concept_Type.selector_simpset_of), by which a
  caller knows that copies made before still stand.  And the names of one structure
  (Concept_Type.equal_parts)*)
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
  component; and a field that two parts of the variable structure share, on one of them as the same
  field on the other\<close>

ML \<open>
val _ = values \<^const_name>\<open>ring.plus\<close>
 [("monoid.mult (group.monoid (ring.add (pair_of.left ?S))) = ring.plus (pair_of.left ?S)", "?"),
  ("monoid.mult (group.monoid (ring.add ?S)) = ring.plus ?S", "?")];
val _ = values \<^const_name>\<open>monoid.carrier\<close>
 [("monoid.carrier (group.monoid (ring.add (pair_of.left ?S))) = monoid.carrier (ring.monoid (pair_of.left ?S))", "?"),
  ("monoid.carrier (group.monoid (ring.add ?S)) = monoid.carrier (ring.monoid ?S)", "?"),
  ("monoid.carrier (near.add ?S) = monoid.carrier (near.monoid ?S)", "?")];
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

text \<open>Of an instance the same field of a parameter: sub has none, while field shares its product
  with its units.  A value that begins with a pattern; UNIV.  The value of one at lam, a
  parameter, has no constant\<close>

ML \<open>
val _ = values \<^const_name>\<open>monoid.mult\<close>
 [("monoid.mult (group.monoid (field.units ?S)) = monoid.mult (ring.monoid (field.ring ?S))", "?")];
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

text \<open>A leaf that does not unfold gives a value too, where it is read as it stands and where a
  header maps a field to it, marked with the equation x.f that unfolds it: the user's simp does
  not read it.  zu: a monoid no clause of which is transparent; zv: one whose clause one is; zur:
  a ring whose clause zero alone is, its fields read also through ring.add; zw: one whose product
  is that of zu, read through both, the names in the order met; zt: one whose clauses are
  transparent, with a leaf of zu below the head of one, as the user's simp reads it and read
  through zu.  UNIV stays left out\<close>

consts um :: "int \<Rightarrow> int \<Rightarrow> int"  uo :: int  up :: "int \<Rightarrow> int \<Rightarrow> int"  uz :: int
  un :: "int \<Rightarrow> int"  us :: "int \<Rightarrow> int"

setup \<open>fn thy =>
  let
    fun path p = map (rpair Position.none) (space_explode "." p);
    fun def n concept wh thy =
      Concept_Type.define_instance (Proof_Context.init_global thy)
        {family = NONE, name = Binding.name n, define = true, concept = ([\<^typ>\<open>int\<close>], concept),
         params = [], where_ = map (apsnd (apfst path)) wh, premises = [], conditions = NONE}
        thy
      |> (fn {define, ...} => define [] thy)
      |> snd;
    val monoid = [("carrier", "UNIV"), ("mult", "um"), ("one", "uo")];
  in
    thy
    |> def "zu" \<^type_name>\<open>monoid\<close> (map (pair false) monoid)
    |> def "zv" \<^type_name>\<open>monoid\<close> (map (fn c => (fst c = "one", c)) monoid)
    |> def "zur" \<^type_name>\<open>ring\<close>
      (map (fn c => (fst c = "zero", c))
        (monoid @ [("plus", "up"), ("zero", "uz"), ("neg", "un")]))
    |> def "zw" \<^type_name>\<open>monoid\<close>
      (map (pair false) [("carrier", "UNIV"), ("mult", "monoid.mult zu"), ("one", "uo")])
    |> def "zt" \<^type_name>\<open>monoid\<close>
      (map (pair true) [("carrier", "UNIV"), ("mult", "um"), ("one", "us (monoid.one zu)")])
  end\<close>

ML \<open>
val values = Test.check_values \<^theory>;
val _ = values \<^const_name>\<open>um\<close>
 [("monoid.mult zt = um", "!"),
  ("monoid.mult zu = um", "! by Values_Test.zu.mult"),
  ("monoid.mult (ring.monoid zur) = um", "! by Values_Test.zur.mult"),
  ("monoid.mult zv = um", "! by Values_Test.zv.mult"),
  ("monoid.mult zw = um", "! by Values_Test.zw.mult, Values_Test.zu.mult")];
val _ = values \<^const_name>\<open>uo\<close>
 [("monoid.one zu = uo", "! by Values_Test.zu.one"),
  ("monoid.one (ring.monoid zur) = uo", "! by Values_Test.zur.one"),
  ("monoid.one zv = uo", "!"),
  ("monoid.one zw = uo", "! by Values_Test.zw.one")];
val _ = values \<^const_name>\<open>up\<close>
 [("ring.plus zur = up", "! by Values_Test.zur.plus"),
  ("monoid.mult (group.monoid (ring.add zur)) = up", "! by Values_Test.zur.plus")];
val _ = values \<^const_name>\<open>un\<close>
 [("ring.neg zur = un", "! by Values_Test.zur.neg"),
  ("group.inv (ring.add zur) = un", "! by Values_Test.zur.neg")];
val _ =
  values \<^const_name>\<open>uz\<close>
    [("ring.zero zur = uz", "!"), ("monoid.one (group.monoid (ring.add zur)) = uz", "!")];
(*the reads of the header on zur are not among the values of the fields of the concept*)
val _ = values \<^const_name>\<open>ring.plus\<close>
 [("monoid.mult (group.monoid (ring.add (pair_of.left ?S))) = ring.plus (pair_of.left ?S)", "?"),
  ("monoid.mult (group.monoid (ring.add ?S)) = ring.plus ?S", "?")];
val _ = values \<^const_name>\<open>us\<close>
 [("monoid.one zt = us (monoid.one zu)", "!"),
  ("monoid.one zt = us uo", "! by Values_Test.zu.one")];
val _ = values \<^const_name>\<open>top\<close> [];
\<close>

text \<open>A leaf that does not unfold under a binder: the field of fq is the product of pq at k, as
  that of ft is the product of pt, whose clauses are transparent\<close>

consts gq :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"  gk :: "nat \<Rightarrow> nat"
concept_instance pq: "nat monoid" where carrier = UNIV  mult = "gq k"  one = "gk k" for k :: nat
  sorry
concept_instance pt: "nat monoid"
  where carrier = UNIV (transparent)  mult = "gq k" (transparent)  one = "gk k" (transparent)
  for k :: nat
  sorry
concept 'a fam = fam_f :: "nat \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept_instance fq: "nat fam" where fam_f = "\<lambda>k. monoid.mult (pq k)" (transparent) sorry
concept_instance ft: "nat fam" where fam_f = "\<lambda>k. monoid.mult (pt k)" (transparent) sorry

ML \<open>
val _ = Test.check_values \<^theory> \<^const_name>\<open>gq\<close>
 [("fam.fam_f fq = gq", "! by Values_Test.pq.mult"),
  ("fam.fam_f ft = gq", "!"),
  ("monoid.mult (pq ?k) = gq ?k", "! by Values_Test.pq.mult"),
  ("monoid.mult (pt ?k) = gq ?k", "!")];
\<close>

text \<open>A value that the header computes, at an instance no clause of which is transparent (qu): as
  the user's simp reads it, with the leaves of qu, and read through them\<close>

concept_instance qu: field
  where carrier = qc  mult = qm  one = q1  plus = qa  zero = q0  neg = qn  recip = qr
  sorry

ML \<open>
val _ = Test.check_values \<^theory> \<^const_name>\<open>minus\<close>
 [("monoid.carrier (group.monoid (field.units ?S)) = " ^
    "monoid.carrier (ring.monoid (field.ring ?S)) - {ring.zero (field.ring ?S)}", "?"),
  ("monoid.carrier (group.monoid (field.units qf)) = qc - {q0}", "!"),
  ("monoid.carrier (group.monoid (field.units qu)) = " ^
    "monoid.carrier (ring.monoid (field.ring qu)) - {ring.zero (field.ring qu)}", "!"),
  ("monoid.carrier (group.monoid (field.units qu)) = qc - {q0}",
    "! by Values_Test.qu.carrier, Values_Test.qu.zero")];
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


section \<open>Names of one structure\<close>

text \<open>Concept_Type.equal_parts, each pair as an equation.  Of a concept: a part that its header
  gives by \<S> (ep_cr), a component given leaf by leaf (ep_lf), and one turned round twice
  (ep_op2), its leaves compared up to eta, beside the node that its header gives; a node that its
  header gives as an instance (ep_fx), and one that it gives as views over \<S> that are no part of
  it (ep_tn); none for a component whose leaves differ (ring), nor for a descendant without views
  of its own: the pairs of its ancestor are not repeated (ep_cr2).  Of an instance: what its
  sources give, also for another name of a part (ep_x0), an alias (ep_x1), and at a parameter
  (ep_d1).  The pairs of a concept hold where the concept does\<close>

concept 'a ep_dr = "'a monoid" + ep_di :: "'a \<Rightarrow> 'a"
concept 'a ep_cr = "'a monoid" + ep_cx :: 'a + d: "'a ep_dr" where monoid = "\<S>"
concept 'a ep_lf = "'a monoid" + ep_nn :: 'a + m: "'a monoid" where carrier = carrier mult = mult one = one
concept 'a ep_op = "'a monoid" + ep_k :: 'a
  + op: "'a monoid" where carrier = carrier  mult = "\<lambda>x y. mult y x"  one = one
concept 'a ep_op2 = "'a ep_op" + ep_j :: 'a + v: "'a ep_op" where monoid = op
concept 'a ep_cr2 = "'a ep_cr" + ep_z :: 'a
concept 'a ep_tf = "'a monoid"
  + f: "'a monoid" where carrier = carrier  mult = "\<lambda>x y. one"  one = one
concept 'a ep_tg = "'a monoid"
  + g: "'a monoid" where carrier = "insert one carrier"  mult = mult  one = one
concept 'a ep_tn = "'a monoid" + a: "'a ep_tf" where monoid = "\<S>"
  + x: "'a ep_tg" where monoid = "ep_tf.f (ep_tg.g (ep_tf.f a))"

concept_instance ep_m0: "int monoid" where carrier = UNIV  mult = "(+)"  one = "0 :: int" sorry
concept_instance ep_d0: "int ep_dr" where monoid = ep_m0  ep_di = uminus sorry
concept_instance ep_x0: "int ep_cr" where d = ep_d0  ep_cx = "1 :: int" sorry
concept_instance ep_x1: "int ep_cr" = ep_x0 sorry
concept_instance ep_d1: "nat ep_dr" where monoid = "par k"  ep_di = id for k :: nat sorry
concept 'a ep_fx = ep_y :: 'a + d: "int ep_dr" where monoid = ep_m0

ML \<open>
fun equal_parts ctxt name expected =
  Test.check_terms ctxt ("the names of one structure of " ^ name)
    (map (rpair "" o HOLogic.mk_eq) (Concept_Type.equal_parts (Proof_Context.theory_of ctxt) name))
    (map (rpair "" o Test.term ctxt) expected);
val _ = equal_parts \<^context> \<^type_name>\<open>ep_cr\<close> ["ep_dr.monoid (ep_cr.d ?S) = ep_cr.monoid ?S"];
val _ = equal_parts \<^context> \<^type_name>\<open>ep_lf\<close> ["ep_lf.m ?S = ep_lf.monoid ?S"];
val _ = equal_parts \<^context> \<^type_name>\<open>ep_op2\<close>
 ["ep_op.monoid (ep_op2.v ?S) = ep_op.op (ep_op2.ep_op ?S)",
  "ep_op.op (ep_op2.v ?S) = ep_op.monoid (ep_op2.ep_op ?S)"];
val _ = equal_parts \<^context> \<^type_name>\<open>ep_fx\<close> ["ep_dr.monoid (ep_fx.d ?S) = ep_m0"];
val _ = equal_parts \<^context> \<^type_abbrev>\<open>ep_tn\<close>
 ["ep_tn.a ?S = ?S", "ep_tn.x ?S = ep_tf.f (ep_tg.g (ep_tf.f (ep_tn.a ?S)))"];
val _ = equal_parts \<^context> \<^type_name>\<open>ring\<close> [];
val _ = equal_parts \<^context> \<^type_name>\<open>ep_cr2\<close> [];
val _ = equal_parts \<^context> \<^const_name>\<open>ep_d0\<close> ["ep_dr.monoid ep_d0 = ep_m0"];
val _ = equal_parts \<^context> \<^const_name>\<open>ep_x0\<close>
 ["ep_cr.monoid ep_x0 = ep_dr.monoid ep_d0",
  "ep_cr.d ep_x0 = ep_d0",
  "ep_dr.monoid (ep_cr.d ep_x0) = ep_dr.monoid ep_d0"];
val _ = equal_parts \<^context> \<^const_name>\<open>ep_x1\<close>
 ["ep_x1 = ep_x0",
  "ep_cr.monoid ep_x1 = ep_cr.monoid ep_x0",
  "ep_cr.d ep_x1 = ep_cr.d ep_x0",
  "ep_dr.monoid (ep_cr.d ep_x1) = ep_cr.monoid ep_x0"];
val _ = equal_parts \<^context> \<^const_name>\<open>ep_d1\<close> ["ep_dr.monoid (ep_d1 ?k) = par ?k"];
\<close>

text \<open>A field with arguments whose value is a structure: of an instance, where it does not unfold
  too (ep_s0), also one that eta-contraction made a function (ep_s1), and one with a leaf that
  does not unfold below its head, as the user's simp reads it and read through (ep_s2); where a
  header gives it (ep_hd).  An equation of rewrites between structures, under the instance in its
  left side alone (ep_m2)\<close>

concept 'a ep_sh = ep_sec :: "'a set \<Rightarrow> 'a monoid"
concept 'a ep_hd = q: "'a monoid" + p: "'a ep_sh" where ep_sec = "\<lambda>U. q"
concept_instance ep_s0: "int ep_sh" where ep_sec = "\<lambda>U. ep_m0" sorry
concept_instance ep_rn: "int monoid" where carrier = U  mult = "(+)"  one = "0 :: int"
  for U :: "int set"
  sorry
concept_instance ep_s1: "int ep_sh" where ep_sec = ep_rn sorry
concept_instance ep_s2: "int ep_sh" where ep_sec = "\<lambda>U. ep_rn (monoid.carrier ep_m0)" (transparent)
  sorry
consts ep_sb :: "int monoid \<Rightarrow> int set \<Rightarrow> int monoid"
concept_instance ep_m2: "int monoid" where carrier = UNIV  mult = "(+)"  one = "0 :: int"
  rewrites "ep_sb ep_m2 H = ep_rn H"
  sorry

ML \<open>
val _ = equal_parts \<^context> \<^const_name>\<open>ep_s0\<close> ["ep_sh.ep_sec ep_s0 ?U = ep_m0"];
val _ = equal_parts \<^context> \<^const_name>\<open>ep_s1\<close> ["ep_sh.ep_sec ep_s1 ?x = ep_rn ?x"];
val _ = equal_parts \<^context> \<^const_name>\<open>ep_s2\<close>
 ["ep_sh.ep_sec ep_s2 ?U = ep_rn (monoid.carrier ep_m0)", "ep_sh.ep_sec ep_s2 ?U = ep_rn UNIV"];
val _ = equal_parts \<^context> \<^type_name>\<open>ep_hd\<close> ["ep_sh.ep_sec (ep_hd.p ?S) ?U = ep_hd.q ?S"];
val _ = equal_parts \<^context> \<^const_name>\<open>ep_m2\<close> ["ep_sb ep_m2 ?x = ep_rn ?x"];
val _ = equal_parts \<^context> \<^const_name>\<open>ep_rn\<close> [];
val _ = Test.check_values \<^theory> \<^const_name>\<open>ep_m0\<close>
 [("ep_sh.ep_sec ep_s0 ?U = ep_m0", "! by Values_Test.ep_s0.ep_sec")];

(*concept ?S ==> u = u', by the equality of the type of u and the equations of the views*)
fun proved concepts (u, u') =
  let
    val thy = \<^theory>;
    val S = the_single (Term.add_vars u []);
    val (q, _) = the (Concept_Type.owner_of_type thy (fastype_of u));
    val views = maps (map #concept_eq o #views o Concept_Type.the_info thy) concepts;
    val prop =
      Logic.mk_implies
        (HOLogic.mk_Trueprop (Const (\<^const_name>\<open>concept\<close>, #2 S --> HOLogic.boolT) $ Var S),
          HOLogic.mk_Trueprop (HOLogic.mk_eq (u, u')));
    val ([prop'], ctxt) = Variable.import_terms true [prop] \<^context>;
  in
    can (Goal.prove ctxt [] [] prop') (fn {context, ...} =>
      resolve_tac context [the (Concept_Type.equality thy q)] 1 THEN
      ALLGOALS (asm_full_simp_tac (Simplifier.add_simps views context)))
  end;
val _ =
  [\<^type_name>\<open>ep_cr\<close>, \<^type_name>\<open>ep_lf\<close>, \<^type_name>\<open>ep_op2\<close>,
   \<^type_abbrev>\<open>ep_tn\<close>] |> List.app (fn c =>
    Test.check ("the pairs of " ^ c ^ " hold")
      (forall (proved
          [\<^type_name>\<open>monoid\<close>, \<^type_name>\<open>ep_dr\<close>, \<^type_name>\<open>ep_cr\<close>,
           \<^type_name>\<open>ep_lf\<close>, \<^type_name>\<open>ep_op\<close>, \<^type_name>\<open>ep_op2\<close>,
           \<^type_abbrev>\<open>ep_tf\<close>, \<^type_abbrev>\<open>ep_tg\<close>,
           \<^type_abbrev>\<open>ep_tn\<close>])
        (Concept_Type.equal_parts \<^theory> c)));
\<close>

end
