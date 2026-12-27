(*tests of the sources of views with a qualifier recognised from others = t; the values of a
  leaf given more than once; and a source whose condition a premise writes another way, up to eta*)
theory Core_Test_View_Source
  imports Core_Test2
begin

text \<open>A ring whose major parent is the additive group, the multiplication a view with a
  qualifier; the same with a field of its own; and the ring of the plans, whose major parent is
  the multiplicative monoid, the additive group a view with a qualifier.\<close>

concept 'a ring = "'a comm_group" + mul: "'a monoid" where carrier = carrier
concept 'a pring = "'a comm_group" + mul: "'a monoid" where carrier = carrier + pt :: 'a
concept 'a ringm = "'a monoid" + add: "'a comm_group" where carrier = carrier

concept_instance int_r: ring
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
    mul.mult = "(*)" (transparent)  mul.one = "1" (transparent)
  by (auto simp: algebra_simps)

concept_instance int_pr: pring
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
    mul.mult = "(*)" (transparent)  mul.one = "1" (transparent)  pt = "0" (transparent)
  by (auto simp: algebra_simps)

concept_instance int_rm: ringm
  where carrier = "UNIV :: int set" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)
    add.mult = "(+)" (transparent)  add.one = "0" (transparent)  add.inv = "uminus" (transparent)
  by (auto simp: algebra_simps)


section \<open>Recognised\<close>

text \<open>A leaf of the major chain changed: no node of it agrees, the view mul does; the user
  proves the additive group alone.\<close>

concept_instance r2: ring
  where mult = "\<lambda>x y. y + x" (transparent)  others = int_r (transparent)
  apply (tactic \<open>left (5, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>r2\<close> [\<^const_name>\<open>ring.mul\<close>], [\<^term>\<open>ring.mul int_r\<close>]));
\<close>

text \<open>The opposite ring: the additive group, a view, is taken from int_rm; the user proves the
  monoid of the multiplication alone, on a parameter too.\<close>

concept_instance rop: ringm
  where mult = "\<lambda>x y. y * x" (transparent)  others = int_rm (transparent)
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>rop\<close> [\<^const_name>\<open>ringm.add\<close>],
        [\<^term>\<open>ringm.add int_rm\<close>]));
\<close>

concept_instance rop2: ringm
  where mult = "\<lambda>x y. monoid.mult (ringm.monoid R) y x" (transparent)  others = R (transparent)
  if R: "'a ringm"
  apply (tactic \<open>left (5, 0) \<^context>\<close>)
  oops

text \<open>The equation of the view and its source has no condition: without the condition on R, the
  user is left with the goal comm_group (ringm.add R), not the eight axioms of the additive
  group.\<close>

concept_instance rop3: ringm
  where mult = "\<lambda>x y. monoid.mult (ringm.monoid R) y x" (transparent)  others = R (transparent)
  for R :: "'a ringm"
  apply (tactic \<open>left (6, 1) \<^context>\<close>)
  oops

text \<open>A field of its own changed: the source of the major chain is the group node, and the
  view mul is taken from int_pr; nothing is left, on a parameter too.  The view of the instance
  is then written as that of its source.\<close>

concept_instance r6: pring
  where pt = "1" (transparent)  others = int_pr (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>r6\<close> [\<^const_name>\<open>pring.comm_group\<close>],
        [\<^term>\<open>pring.comm_group int_pr\<close>]));
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>r6\<close> [\<^const_name>\<open>pring.mul\<close>], [\<^term>\<open>pring.mul int_pr\<close>]));
\<close>

lemma "pring.mul r6 = pring.mul int_pr" by simp

concept_instance r7: pring
  where pt = p (transparent)  others = R (transparent)
  if R: "'a pring"
  for p :: 'a
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>r7\<close> [\<^const_name>\<open>pring.mul\<close>], [\<^term>\<open>pring.mul (R :: 'a pring)\<close>]));
\<close>

text \<open>The whole structure from a parameter of which only the two views are known: the source
  of the whole does not cover the view, which is taken from R.\<close>

concept_instance r5: ring = R (transparent)
  if a: "comm_group (ring.comm_group R)" and m: "monoid (ring.mul R)"
  for R :: "'a ring"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (length (sources_at thy \<^const_name>\<open>r5\<close> []) = 1);
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>r5\<close> [\<^const_name>\<open>ring.mul\<close>], [\<^term>\<open>ring.mul (R :: 'a ring)\<close>]));
\<close>

text \<open>Beside a source of the major chain given by the name of the major parent.\<close>

concept_instance r11: ring
  where comm_group = "ring.comm_group int_r" (transparent)  others = int_r (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>r11\<close> [\<^const_name>\<open>ring.comm_group\<close>],
        [\<^term>\<open>ring.comm_group int_r\<close>]));
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>r11\<close> [\<^const_name>\<open>ring.mul\<close>], [\<^term>\<open>ring.mul int_r\<close>]));
\<close>

text \<open>Beside a source of the major chain given by the member of a family that the instance
  continues.\<close>

concept_family fr

concept_instance fr: group = "ring.comm_group int_r" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance fr: comm_group
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

concept_instance fr: ring
  where others = int_r (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>fr.ring\<close> [\<^const_name>\<open>ring.comm_group\<close>],
        [\<^term>\<open>fr.group\<close>]));
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>fr.ring\<close> [\<^const_name>\<open>ring.mul\<close>],
        [\<^term>\<open>ring.mul int_r\<close>]));
\<close>


section \<open>Not recognised\<close>

text \<open>The view given whole by a clause: its source is that term, once.\<close>

concept_instance r3: ring
  where mult = "\<lambda>x y. y + x" (transparent)  mul = "ring.mul int_r" (transparent)  others = int_r (transparent)
  apply (tactic \<open>left (5, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>r3\<close> [\<^const_name>\<open>ring.mul\<close>], [\<^term>\<open>ring.mul int_r\<close>]));
\<close>

text \<open>A view of the major parent, covered by the source of that parent: it has no source of its
  own.\<close>

concept 'a pring2 = "'a ring" + pt :: 'a

concept_instance int_p2: pring2
  where ring = int_r (transparent)  pt = "0" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance p2: pring2
  where pt = "1" (transparent)  others = int_p2 (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>p2\<close> [\<^const_name>\<open>pring2.ring\<close>], [\<^term>\<open>pring2.ring int_p2\<close>]));
  val _ =
    \<^assert>
      (null (sources_at thy \<^const_name>\<open>p2\<close> [\<^const_name>\<open>pring2.ring\<close>, \<^const_name>\<open>ring.mul\<close>]));
\<close>

text \<open>A leaf of the view changed.\<close>

concept_instance r4: ring
  where mul.mult = "\<lambda>x y. y * x" (transparent)  others = int_r (transparent)
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

ML \<open>val _ = \<^assert> (null (sources_at \<^theory> \<^const_name>\<open>r4\<close> [\<^const_name>\<open>ring.mul\<close>]))\<close>

text \<open>Every leaf of the view written, the shared carrier too: others gave none of them, so the
  user proves the monoid of the view.\<close>

concept_instance r7w: pring
  where pt = p (transparent)  carrier = "monoid.carrier (group.monoid (pring.comm_group R))" (transparent)
    mul.mult = "monoid.mult (pring.mul R)" (transparent)  mul.one = "monoid.one (pring.mul R)" (transparent)  others = R (transparent)
  if R: "'a pring"
  for p :: 'a
  apply (tactic \<open>left (5, 0) \<^context>\<close>)
  using R monoid.closed[of "pring.mul R"] monoid.assoc[of "pring.mul R"]
    monoid.unit[of "pring.mul R"]
  by auto

ML \<open>val _ = \<^assert> (null (sources_at \<^theory> \<^const_name>\<open>r7w\<close> [\<^const_name>\<open>pring.mul\<close>]))\<close>

text \<open>The carrier that the view shares comes from G by the clause on comm_group, not from
  int_r: not every leaf of the view agrees with ring.mul int_r.\<close>

concept_instance r11b: ring
  where comm_group = G (transparent)  others = int_r (transparent)
  if G: "comm_group G"
  for G :: "int comm_group"
  apply (tactic \<open>left (5, 0) \<^context>\<close>)
  oops

text \<open>A view whose header gives one of its leaves a value (no q = t can be written for it
  either): the declaration is made, the view built leaf by leaf.\<close>

concept 'a uring = "'a comm_group" + mul: "'a monoid" where carrier = "UNIV"

concept_instance int_u: uring
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
    mul.mult = "(*)" (transparent)  mul.one = "1" (transparent)
  by (auto simp: algebra_simps)

concept_instance u2: uring
  where mult = "\<lambda>x y. y + x" (transparent)  others = int_u (transparent)
  apply (tactic \<open>left (8, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

ML \<open>val _ = \<^assert> (null (sources_at \<^theory> \<^const_name>\<open>u2\<close> [\<^const_name>\<open>uring.mul\<close>]))\<close>


section \<open>A leaf given more than once\<close>

text \<open>Every value of a leaf is compared with the value stored, by the selector Simpset alone: a
  value read through a node and simplified counts as the same (plan of zone C, 5.4).\<close>

concept 'a ordered_group = "'a group" + ord: "'a order" where carrier = carrier

concept_instance ioc: order where carrier = "UNIV :: int set" (transparent)  le = "(\<le>)" (transparent)
  by simp

text \<open>carrier written, and given again through ord.\<close>

concept_instance ogc1: ordered_group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)  ord = ioc (transparent)
  apply (tactic \<open>left (4, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

ML \<open>
  val thy = \<^theory>;
  fun error_of s = complaint thy ("concept_instance " ^ s);
  val fields = " where carrier = \"UNIV :: int set\"  mult = \"(+)\"  one = \"0\"  inv = \"uminus\"";

  (*two clauses give carrier; ord and a leaf of it give that leaf: the same values*)
  val _ = check (error_of ("e: ordered_group" ^ fields ^
    "  ord.carrier = \"UNIV\"  ord.le = \"(\<le>)\" by (auto simp: algebra_simps)")) "no error";
  val _ = check (error_of ("e: ordered_group" ^ fields ^
    "  ord = ioc  ord.le = \"(\<le>)\" by (auto simp: algebra_simps)")) "no error";
  val _ = check (error_of ("e: ordered_group" ^ fields ^
    "  ord = ioc  ord.carrier = \"UNIV\" by (auto simp: algebra_simps)")) "no error";

  (*equal in HOL, but not by the selector Simpset; a leaf of ord that differs*)
  val _ = check (error_of ("e: ordered_group" ^ fields ^
      "  ord.carrier = \"{x. True}\"  ord.le = \"(\<le>)\""))
    ("The same component \"carrier\" of \"e\" is given different values\n" ^
      "  carrier⌂ = UNIV\n  ord.carrier⌂ = {x. True}\n" ^
      "The specifications must be identical in term");
  val _ = check (error_of ("e: ordered_group" ^ fields ^ "  ord = ioc  ord.le = \"(<)\""))
    ("The same component \"ord.le\" of \"e\" is given different values\n" ^
      "  ord.le⌂ = (\<le>)\n  ord.le⌂ = (<)\n" ^
      "The specifications must be identical in term");

  (*the example of the plan: the value written is stored, and each mark points at its clause*)
  val msg = error_of ("e: ordered_group where mult = \"(+)\"  one = \"0\"  inv = \"uminus\"\n" ^
    "  carrier = \"{x :: int. True}\"\n  ord = ioc");
  val _ = check msg
    ("The same component \"carrier\" of \"e\" is given different values\n" ^
      "  carrier⌂ = {x. True}\n  ord.carrier⌂ = UNIV\n" ^
      "The specifications must be identical in term");
  val _ = \<^assert> (places_of msg = ["2", "3"]);
\<close>

text \<open>A leaf whose value is a lambda with pattern matching, given by the clause on group and
  written again: the comparison reads it back as it was written, which the selector Simpset
  does not do elsewhere.\<close>

concept_instance pgc: group
  where carrier = "UNIV :: (int \<times> int) set" (transparent)  mult = "\<lambda>(a, b) (c, d). (a + c, b + d)" (transparent)
    one = "(0, 0)" (transparent)  inv = "\<lambda>(a, b). (- a, - b)" (transparent)
  by (auto simp: algebra_simps)

concept_instance pgc2: ordered_group
  where group = pgc (transparent)  mult = "\<lambda>(a, b) (c, d). (a + c, b + d)" (transparent)  ord.le = "\<lambda>_ _. True" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ = check (complaint \<^theory> ("concept_instance e: ordered_group where group = pgc  " ^
      "mult = \"\<lambda>(a, b) (c, d). (a + c, b - d)\"  ord.le = \"\<lambda>_ _. True\""))
    ("The same component \"mult\" of \"e\" is given different values\n" ^
      "  group.mult⌂ = \<lambda>(a, b) (c, d). (a + c, b + d)\n" ^
      "  mult⌂ = \<lambda>(a, b) (c, d). (a + c, b - d)\n" ^
      "The specifications must be identical in term");
\<close>

text \<open>In a family, the value that a member continues is compared with the value that a view
  gives: the same carrier.\<close>

concept_instance iac: comm_group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  by (auto simp: algebra_simps)

concept_family fic

concept_instance fic: monoid where carrier = "UNIV :: int set" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)
  by (auto simp: algebra_simps)

concept_instance fic: ringm where add = iac (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

text \<open>The same with another carrier: the value that the member continues is reported.\<close>

concept_family fic0

concept_instance fic0: monoid where carrier = "{0 :: int..}" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)
  by (auto simp: algebra_simps)

ML \<open>
  val _ = check (complaint \<^theory> "concept_instance fic0: ringm where add = iac")
    ("The component \"carrier\" of \"fic0.ringm\" has been defined as \"{0..}\", " ^
      "but here you specified a different value \"UNIV\"\n" ^
      "The value comes from \"add\"⌂. The concept \"ringm\" itself specifies \"add.carrier\" as " ^
      "\"carrier\"");
\<close>

text \<open>others is never compared.  The carrier comes from add; where the carrier of the term of
  others is another, its node is not recognised and the user proves the axioms of a monoid.\<close>

concept_instance imc: monoid where carrier = "UNIV :: int set" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)
  by (auto simp: algebra_simps)
concept_instance imc0: monoid where carrier = "{x :: int. 0 \<le> x}" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)
  by (auto simp: algebra_simps)

concept_instance rmc6: ringm where others = imc (transparent)  add = iac (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance rmc7: ringm where others = imc0 (transparent)  add = iac (transparent)
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

lemma "monoid.carrier (ringm.monoid rmc7) = UNIV" by simp

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (eq_list (op aconv)
    (sources_at thy \<^const_name>\<open>rmc6\<close> [\<^const_name>\<open>ringm.monoid\<close>], [\<^term>\<open>imc\<close>]));
  val _ = \<^assert> (null (sources_at thy \<^const_name>\<open>rmc7\<close> [\<^const_name>\<open>ringm.monoid\<close>]));
\<close>


section \<open>A source written another way by its condition\<close>

text \<open>The term of a source and the premise that says its concept write one structure in two
  ways that differ by eta, as a user may write them.  The type layer keeps the implication from
  the instance to the term all the same: the equation of the part with its source has the premise
  of the instance only.\<close>

definition wrapm :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a monoid \<Rightarrow> 'a monoid" where "wrapm f K = K"

concept_instance at_eta: "'a pointed"
  where monoid = "wrapm (\<lambda>x. f x) K" (transparent)
    pt = "monoid.one K" (transparent)
  if W: "monoid (wrapm f K)"
  for f :: "'a \<Rightarrow> 'a" and K :: "'a monoid"
  using W by (simp add: wrapm_def)

ML \<open>
  val _ = \<^assert> (exists (is_some o #forward) (sources \<^theory> \<^const_name>\<open>at_eta\<close>));
  val _ =
    \<^assert> (Thm.nprems_of (the (Concept_Type.source_equation \<^context>
      \<^term>\<open>pointed.monoid (at_eta f K)\<close>)) = 1);
\<close>

text \<open>simp rewrites by that equation where the solver concept_fact cannot prove the premise of
  the source\<close>

lemma "concept (at_eta f K) \<Longrightarrow> pointed.monoid (at_eta f K) = wrapm (\<lambda>x. f x) K"
  supply [[concept_fact_solver_in_simp = false]] by simp

text \<open>An equation of rewrites that says the part is its source is judged redundant here too.\<close>

concept_instance at_eta2: "'a pointed"
  where monoid = "wrapm (\<lambda>x. f x) K" (transparent)
    pt = "monoid.one K" (transparent)
  rewrites r: "dbl (pointed.monoid (at_eta2 f K)) y = dbl (wrapm (\<lambda>x. f x) K) y"
  if W: "monoid (wrapm f K)"
  for f :: "'a \<Rightarrow> 'a" and K :: "'a monoid"
  using W by (simp add: wrapm_def)

ML \<open>
  val _ =
    \<^assert> (is_none (try (Global_Theory.get_thms \<^theory>) "Core_Test_View_Source.at_eta2.r"));
\<close>

text \<open>An instance without that implication: the equation has both premises, and the premise of
  the instance only where a context assumes the implication written the other way, as the context
  that judges an equation of rewrites does.\<close>

concept_instance at_eta0: "'a pointed"
  where monoid = "wrapm (\<lambda>x. f x) K" (transparent)
    pt = "monoid.one K" (transparent)
  if W: "monoid K"
  for f :: "'a \<Rightarrow> 'a" and K :: "'a monoid"
  using W by (auto simp: wrapm_def monoid.closed monoid.assoc)

ML \<open>
  val ctxt = \<^context>;
  val t = \<^term>\<open>pointed.monoid (at_eta0 f K)\<close>;
  val assuming =
    Variable.declare_term t ctxt
    |> Concept_Type.assume_implications
        [\<^prop>\<open>concept (at_eta0 f K) \<Longrightarrow> concept (wrapm f K)\<close>];
  val _ = \<^assert> (Thm.nprems_of (the (Concept_Type.source_equation ctxt t)) = 2);
  val _ = \<^assert> (Thm.nprems_of (the (Concept_Type.source_equation assuming t)) = 1);
\<close>


section \<open>Values the same under the conditions\<close>

text \<open>Two values of a component are compared under the conditions of the instance
  (CONCEPT_DESIGN_C_INSTANCE.md 5): G of idw K is K where K is a group, which the condition
  K: "'a group" says and the parameter K :: "'a group" does not.  sxf takes the whole group.\<close>

concept 'a sx = S :: "'a set"
consts sxf :: "'a group \<Rightarrow> 'a set"
concept 'a wrapg = G: "'a group"

concept_instance idw: "'a wrapg" where G = K (transparent)  if K: "'a group"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance zs: "'a sx" where S = "sxf (wrapg.G (idw K))"  S = "sxf K"  if K: "'a group"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ =
    check (complaint \<^theory>
        ("concept_instance e: \"'a sx\" where S = \"sxf (wrapg.G (idw K))\"  S = \"sxf K\" " ^
          "for K :: \"'a group\""))
      ("The same component \"S\" of \"e\" is given different values\n" ^
        "  S⌂ = sxf G\<^bsub>idw K\<^esub>\n  S⌂ = sxf K\n" ^
        "The specifications must be identical in term");
\<close>

text \<open>The same with one group written through two views of x3: G of x3 has the source K, which
  needs concept K; its view h has the view h of y2 K L, recognised of others, which needs
  nothing.  The two writings meet at sxf K only where K is a group.\<close>

concept ('a, 'b) ghom = GA: "'a group" + GB: "'b group" + map :: "'a \<Rightarrow> 'b"
concept ('a, 'b) hw = h: "('a, 'b) ghom"
concept ('a, 'b) gh2 = G: "'a group" + h: "('a, 'b) ghom" where GA = G
  + k: "('a, 'b) ghom" where GA = G + m2: "('a, 'b) hw" where h = h

concept_instance y2: "('a, 'b) gh2"
  where G = K (transparent)  h.GB = L (transparent)  h.map = "\<lambda>x. undefined" (transparent)
    k.GB = L (transparent)  k.map = "\<lambda>x. undefined" (transparent)
  if K: "'a group" and L: "'b group"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance x3: "('a, 'b) gh2" where G = K (transparent)  others = "y2 K L"
  if K: "'a group" and L: "'b group"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance zx: "'a sx" where S = "sxf (gh2.G (x3 K L))"  S = "sxf (ghom.GA (gh2.h (x3 K L)))"
  if K: "'a group"  for L :: "'b group"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ =
    check (complaint \<^theory>
        ("concept_instance e: \"'a sx\" where S = \"sxf (gh2.G (x3 K L))\"  " ^
          "S = \"sxf (ghom.GA (gh2.h (x3 K L)))\" for K :: \"'a group\" and L :: \"'b group\""))
      ("The same component \"S\" of \"e\" is given different values\n" ^
        "  S⌂ = sxf G\<^bsub>x3 K L\<^esub>\n  S⌂ = sxf GA\<^bsub>gh2.h (x3 K L)\<^esub>\n" ^
        "The specifications must be identical in term");
  (*the constants at the heads of the structures of the premises of an equation; of the equation
    of the source of c at the path*)
  fun heads th =
    map (dest_Const_name o Term.head_of o #2 o Term.dest_comb o HOLogic.dest_Trueprop)
      (Thm.prems_of th);
  fun premise_heads thy c path =
    (case filter (fn {path = path', ...} => path' = path) (sources thy c) of
      [{equation, ...}] => heads equation
    | _ => error "Not one source at the path");
  (*h of x3 agrees with h of y2 K L without the conditions: its source has no premise*)
  val _ =
    \<^assert> (null (premise_heads \<^theory> \<^const_name>\<open>x3\<close> [\<^const_name>\<open>gh2.h\<close>]));
\<close>

text \<open>Where two values differ under the conditions as well, the complaint prints them as the
  comparison under the conditions rewrote them: there G of idw K is K.\<close>

definition pickg :: "'a group \<Rightarrow> 'a group" where "pickg K = K"

ML \<open>
  fun inv_twice suffix =
    complaint \<^theory>
      ("concept_instance e: \"'a wrapg\" where G.inv = \"group.inv K\"  " ^
        "G = \"pickg (wrapg.G (idw K))\" " ^ suffix);
  fun differing shown =
    "The same component \"G.inv\" of \"e\" is given different values\n" ^
      "  G.inv⌂ = inv\<^bsub>K\<^esub>\n  G.inv⌂ = " ^ shown ^ "\n" ^
      "The specifications must be identical in term";
  val _ = check (inv_twice "if K: \"'a group\"") (differing "inv\<^bsub>pickg K\<^esub>");
  val _ =
    check (inv_twice "for K :: \"'a group\"")
      (differing "inv\<^bsub>pickg (wrapg.G (idw K))\<^esub>");
\<close>

text \<open>In the block of a concept the comparison is under the fact of the block.  The value of
  G.inv written agrees with the inverse of pickg \<S> only there, so the source of G rests on it:
  its equation has the premise of the instance besides that of pickg \<S>.\<close>

concept_instance (in group) wb: "'a wrapg"
  where G.inv = "group.inv (pickg (wrapg.G (idw \<S>)))"  G = "pickg \<S>"
  apply (tactic \<open>left (7, 0) \<^context>\<close>)
  by (simp_all add: pickg_def monoid.closed monoid.assoc group.inv_closed group.l_inv group_axiom
    group.monoid[OF group_axiom])

ML \<open>
  val _ =
    \<^assert>
      (premise_heads \<^theory> \<^const_name>\<open>group.wb\<close> [\<^const_name>\<open>wrapg.G\<close>] =
        [\<^const_name>\<open>group.wb\<close>, \<^const_name>\<open>pickg\<close>]);
\<close>

text \<open>The same with a condition from which the fact of the block follows, as the condition of
  group.part: the concept of the substructure says that \<S> is a group, and the equation of the
  source of G has the premise of the instance as before.\<close>

concept_instance (in group) wbp: "'a wrapg"
  where G.inv = "group.inv (pickg (wrapg.G (idw \<S>)))"  G = "pickg \<S>"
  if s: "group.sub \<S> H" for H
  apply (tactic \<open>left (7, 0) \<^context>\<close>)
  by (simp_all add: pickg_def monoid.closed monoid.assoc group.inv_closed group.l_inv group_axiom
    group.monoid[OF group_axiom])

ML \<open>
  val _ =
    \<^assert>
      (premise_heads \<^theory> \<^const_name>\<open>group.wbp\<close> [\<^const_name>\<open>wrapg.G\<close>] =
        [\<^const_name>\<open>group.wbp\<close>, \<^const_name>\<open>pickg\<close>]);
\<close>

text \<open>One value agreed only where both \<S>, by the fact of the block, and K, by a condition,
  are groups: the source of V rests on it, so its equation has the premise of the instance
  besides that of the source.\<close>

consts mksx :: "'a group \<Rightarrow> 'a group \<Rightarrow> 'a sx"
concept 'a wsx = V: "'a sx"

concept_instance (in group) wv: "'a wsx"
  where V.S = "sx.S (mksx K \<S>)"  V = "mksx (wrapg.G (idw K)) (wrapg.G (idw \<S>))"
  if K: "'a group"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ =
    \<^assert>
      (premise_heads \<^theory> \<^const_name>\<open>group.wv\<close> [\<^const_name>\<open>wsx.V\<close>] =
        [\<^const_name>\<open>group.wv\<close>, \<^const_name>\<open>mksx\<close>]);
\<close>

text \<open>As wb, outside a block, where a condition says the concept of the source:
  concept (pickg K) follows from concept (wk K) by the implication of the instance, so the
  equation has the premise of the instance only, as a view on the major chain does.  simp
  rewrites by it where the solver concept_fact cannot prove the premise of the source.\<close>

concept_instance wk: "'a wrapg"
  where G.inv = "group.inv (pickg (wrapg.G (idw K)))"  G = "pickg K"
  if K: "'a group" and P: "group (pickg K)"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ =
    \<^assert>
      (premise_heads \<^theory> \<^const_name>\<open>wk\<close> [\<^const_name>\<open>wrapg.G\<close>] = [\<^const_name>\<open>wk\<close>]);
\<close>

lemma "concept (wk K) \<Longrightarrow> wrapg.G (wk K) = pickg K"
  supply [[concept_fact_solver_in_simp = false]] by simp

text \<open>A view recognised of others = t only under the conditions: the fields of G of w2 K are
  those of G of wr K where K is a group, so G of w2 K is the source of that view, with the premise
  concept (wr K), and stage one does not take the view apart.  G of w2 has its source by a clause
  and rests on no value agreed under the conditions: its equation has the premise of the source.\<close>

concept 'a wrap2 = G: "'a group" + n :: nat

concept_instance w2: "'a wrap2" where G = "pickg K" (transparent)  n = "0" (transparent)
  if K: "'a group" and P: "group (pickg K)"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ =
    \<^assert>
      (premise_heads \<^theory> \<^const_name>\<open>w2\<close> [\<^const_name>\<open>wrap2.G\<close>] = [\<^const_name>\<open>pickg\<close>]);
\<close>

concept_instance wr: "'a wrap2"
  where n = "1"  G.inv = "group.inv (pickg (wrapg.G (idw K)))"  others = "w2 K"
  if K: "'a group" and P: "group (pickg K)"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>wr\<close> [\<^const_name>\<open>wrap2.G\<close>],
        [\<^term>\<open>wrap2.G (w2 (K :: 'a group))\<close>]));
  val _ =
    \<^assert>
      (premise_heads thy \<^const_name>\<open>wr\<close> [\<^const_name>\<open>wrap2.G\<close>] = [\<^const_name>\<open>wr\<close>]);
\<close>

text \<open>Sources made through the header of gh2 of a source that rests on a value agreed only
  under the conditions.  The source of h of zh rests on such a value (G.inv), so its equation has
  the premise concept (zh K L), and so has the source of G made of it, GA of h of y3 K L.  As
  that premise keeps simp from always rewriting h first, the source pickg L that m2.h.GB gives
  is stored at h.GB as well.  Of the two sources made for G of zk, the one stored needs no
  condition: GA of h of y3 K L rests on such a value (h.GB.inv), GA of k of y3 K L does not.\<close>

concept_instance y3: "('a, 'b) gh2"
  where G = "pickg K" (transparent)  h.GB = "pickg L" (transparent)
    h.map = "\<lambda>x. undefined" (transparent)  k.GB = L (transparent)
    k.map = "\<lambda>x. undefined" (transparent)
  if K: "'a group" and L: "'b group" and P: "group (pickg K)" and Q: "group (pickg L)"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance zh: "('a, 'b) gh2"
  where G.inv = "group.inv (pickg (wrapg.G (idw K)))"  m2.h.GB = "pickg L"  h = "gh2.h (y3 K L)"
    k.GB = L  k.map = "\<lambda>x. undefined"
  if K: "'a group" and L: "'b group" and P: "group (pickg K)" and Q: "group (pickg L)"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance zk: "('a, 'b) gh2"
  where h.GB.inv = "group.inv (pickg (wrapg.G (idw L)))"  h = "gh2.h (y3 K L)"
    k = "gh2.k (y3 K L)"
  if K: "'a group" and L: "'b group" and P: "group (pickg K)" and Q: "group (pickg L)"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert>
      (premise_heads thy \<^const_name>\<open>zh\<close> [\<^const_name>\<open>gh2.h\<close>] = [\<^const_name>\<open>zh\<close>]);
  val _ =
    \<^assert>
      (premise_heads thy \<^const_name>\<open>zh\<close> [\<^const_name>\<open>gh2.G\<close>] = [\<^const_name>\<open>zh\<close>]);
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>zh\<close> [\<^const_name>\<open>gh2.h\<close>, \<^const_name>\<open>ghom.GB\<close>],
        [\<^term>\<open>pickg (L :: 'b group)\<close>]));
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>zk\<close> [\<^const_name>\<open>gh2.G\<close>],
        [\<^term>\<open>ghom.GA (gh2.k (y3 (K :: 'a group) (L :: 'b group)))\<close>]));
  val _ =
    \<^assert> (null (premise_heads thy \<^const_name>\<open>zk\<close> [\<^const_name>\<open>gh2.G\<close>]));
\<close>

text \<open>The view of the major parent recognised of others = t only under the conditions: the
  fields of group of gr agree with those of g0 K where K is a group, so gx.group (g0 K) is the
  source of that view and no goal is left.  The same for the whole instance, beside the source of
  group that gw writes: gw K = g0 K holds where both are instances of the concept.\<close>

concept 'a gx = "'a group" + n :: nat

concept_instance g0: "'a gx" where group = "pickg K" (transparent)  n = "0" (transparent)
  if K: "'a group" and P: "group (pickg K)"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance gr: "'a gx"
  where n = "1"  inv = "group.inv (pickg (wrapg.G (idw K)))"  others = "g0 K"
  if K: "'a group" and P: "group (pickg K)"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance gw: "'a gx" where group = "pickg (wrapg.G (idw K))"  others = "g0 K"
  if K: "'a group" and P: "group (pickg K)"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (eq_list (op aconv)
      (sources_at thy \<^const_name>\<open>gr\<close> [\<^const_name>\<open>gx.group\<close>],
        [\<^term>\<open>gx.group (g0 (K :: 'a group))\<close>]));
  val gw_K = \<^term>\<open>gw (K :: 'a group)\<close>;
  val _ =
    \<^assert>
      (Option.map heads
        (Concept_Type.whole_equation (Variable.declare_term gw_K \<^context>) gw_K) =
        SOME [\<^const_name>\<open>gw\<close>, \<^const_name>\<open>g0\<close>]);
\<close>

text \<open>Where all fields agree with those of others = t, some only under the conditions, the
  view recognised is the largest one, the whole instance: the source of gn itself is g0 K, with
  the premise of the instance besides that of g0 K.\<close>

concept_instance gn: "'a gx"
  where n = "0"  inv = "group.inv (pickg (wrapg.G (idw K)))"  others = "g0 K"
  if K: "'a group" and P: "group (pickg K)"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert>
      (eq_list (op aconv)
        (sources_at thy \<^const_name>\<open>gn\<close> [], [\<^term>\<open>g0 (K :: 'a group)\<close>]));
  val _ =
    \<^assert>
      (premise_heads thy \<^const_name>\<open>gn\<close> [] = [\<^const_name>\<open>gn\<close>, \<^const_name>\<open>g0\<close>]);
\<close>

text \<open>A member that defines no constant: its values are compared with those of the member that
  it continues under the concept of that member, which says that K is a group.\<close>

concept 'a sg = S :: "'a set" + G: "'a group"
concept 'a sg2 = "'a sg"
concept_family fs

concept_instance fs: "'a sg" where S = "sxf K" (transparent)  G = K (transparent)  if K: "'a group"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ =
    check (complaint \<^theory>
        "concept_instance fs: \"'a sg2\" where S = \"sxf (pickg K)\" for K :: \"'a group\"")
      ("The component \"S\" of \"fs.sg2\" has been defined as \"sxf K\", " ^
        "but here you specified a different value \"sxf (pickg K)\"");
\<close>

concept_instance fs: "'a sg2" where S = "sxf (sg.G (fs.sg K))"  for K :: "'a group"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

end
