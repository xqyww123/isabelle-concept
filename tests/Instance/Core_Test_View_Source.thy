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

end
