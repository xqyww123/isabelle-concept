(*tests of the members of families in the core of concept_instance*)
theory Core_Test3
  imports Core_Test2
begin

concept 'a comm_monoid = "'a monoid"
  + assumes mcomm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"
concept 'a marked = "'a group" + mark :: 'a
concept 'a tagged = "'a monoid" + tag :: nat
text \<open>a refinement of a refinement, and a concept whose major parent is a refinement\<close>
concept 'a acg = "'a comm_group" + assumes unit_in: "one \<in> carrier"
concept 'a cmark = "'a comm_group" + cm :: 'a

ML \<open>
  fun members thy a = sort_strings (Concept_Instance.members_of_family thy a);
  (*a subgoal is this proposition, or has it as its conclusion or as a premise*)
  fun mentions ctxt s st =
    if Thm.prop_of st aconv Thm.prop_of (Goal.protect 0 Drule.dummy_thm) then all_tac st
    else
      let val t = Syntax.read_prop ctxt s in
        if Thm.prems_of st |> exists (fn goal =>
          goal aconv t orelse Logic.strip_assums_concl goal aconv t orelse
            member (op aconv) (Logic.strip_assums_hyp goal) t)
        then all_tac st
        else error ("No subgoal says " ^ s)
      end;
\<close>


section \<open>Members without parameters\<close>

concept_family z

text \<open>The first member stands apart from every other: it is declared as any instance, by the
  name of the family and of the concept.\<close>

concept_instance z: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>z.monoid\<close> = \<^typ>\<open>int monoid\<close>);
  val _ = \<^assert> (members thy "z" = ["z.monoid"]);
\<close>

lemma "monoid z.monoid" by (rule z.monoid)

text \<open>A member continues the member that provides the nearest view of its major chain: the
  fields of that view are not written, and the type argument of the concept comes from that
  member.  What is said of the part is said of that member, which the second stage proves by
  the fact of that member; the user gets the axiom of a group on the inverse, the other, that
  the inverse is in UNIV, having become True.\<close>

concept_instance z: group
  where inv = "uminus" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  apply (tactic \<open>without "Core_Test3.z.group"\<close>)
  by auto

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>z.group\<close> = \<^typ>\<open>int group\<close>);
  val [{path, term, ...}] = sources thy \<^const_name>\<open>z.group\<close>;
  val _ = \<^assert> (path = [\<^const_name>\<open>group.monoid\<close>] andalso term aconv \<^term>\<open>z.monoid\<close>);
\<close>

lemma "group z.group" by (rule z.group)
lemma "group.monoid z.group = z.monoid" by simp
lemma "monoid.mult (group.monoid z.group) = (+)" by simp

text \<open>A member of a refinement without a condition defines no constant: its name is that of
  the fact, which is said of the member of its type.\<close>

concept_instance z: comm_group
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by auto

lemma "comm_group z.group" by (rule z.comm_group)
lemma "comm_group z.group" by safe

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (not (Sign.declared_const thy "Core_Test3.z.comm_group"));
  val _ = \<^assert> (members thy "z" = ["z.comm_group", "z.group", "z.monoid"]);
\<close>

text \<open>A clause on the major parent that gives the constant of the view says nothing: the
  member continues that member as without it.\<close>

concept_instance z: "int pointed"
  where monoid = z.monoid (transparent)  pt = "0" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val [{path, term, ...}] = sources thy \<^const_name>\<open>z.pointed\<close>;
  val _ = \<^assert> (path = [\<^const_name>\<open>pointed.monoid\<close>] andalso term aconv \<^term>\<open>z.monoid\<close>);
\<close>

text \<open>The term of such a clause is read as any term is: the constant written by an alias or by
  an abbreviation says nothing too.\<close>

concept 'a ptd_a = "'a monoid" + pa :: 'a
concept 'a ptd_b = "'a monoid" + pb :: 'a
concept_family zq

concept_instance zq: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

alias zqm = zq.monoid
abbreviation "zqm' \<equiv> zq.monoid"

concept_instance zq: "int ptd_a"
  where monoid = zqm (transparent)  pa = "0" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance zq: "int ptd_b"
  where monoid = zqm' (transparent)  pb = "0" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    [(\<^const_name>\<open>zq.ptd_a\<close>, \<^const_name>\<open>ptd_a.monoid\<close>),
     (\<^const_name>\<open>zq.ptd_b\<close>, \<^const_name>\<open>ptd_b.monoid\<close>)] |> List.app (fn (c, view) =>
      let val [{path, term, ...}] = sources thy c
      in \<^assert> (path = [view] andalso term aconv \<^term>\<open>zq.monoid\<close>) end);
\<close>

text \<open>A member whose constant has a type variable that no parameter fixes: a clause with the type
  of the part written out says nothing too; at another type it is refused.\<close>

concept_family pw

concept_instance pw: "'a set monoid"
  where carrier = "UNIV" (transparent)  mult = "(\<union>)" (transparent)  one = "{}" (transparent)
  by auto

ML \<open>
  val thy = \<^theory>;
  fun new_member concept rhs =
    complaint thy ("concept_instance pw: \"" ^ concept ^ "\"\n  where monoid = \"" ^ rhs ^
      "\"  pa = \"{}\"");
  val _ = check (new_member "int set ptd_a" "pw.monoid :: int set monoid") "no error";
  val _ = check (new_member "'a set ptd_a" "pw.monoid :: 'a set monoid") "no error";
  val _ = check (new_member "int set ptd_a" "pw.monoid") "no error";
  val _ =
    check (new_member "int set ptd_a" "pw.monoid :: nat set monoid")
      ("Cannot define \"pw.ptd_a\"⌂ with \"monoid = pw.monoid :: nat set monoid\". " ^
        "The monoid part of \"pw.ptd_a\" must be \"pw.monoid\"");
\<close>

text \<open>A deeper member continues the nearest member.\<close>

concept_instance z: marked
  where mark = "1" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

lemma "marked.group z.marked = z.group" by simp
lemma "monoid.one (group.monoid (marked.group z.marked)) = 0" by simp

text \<open>A refinement of a refinement defines no constant either, and is said of the member of
  its type.  A concept whose major parent is a refinement continues the member of the type
  of that parent.\<close>

concept_instance z: acg
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

lemma "acg z.group" by (rule z.acg)

concept_instance z: cmark
  where cm = "0" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>z.cmark\<close> = \<^typ>\<open>int cmark\<close>);
  val [{term, ...}] = sources thy \<^const_name>\<open>z.cmark\<close>;
  val _ = \<^assert> (term aconv \<^term>\<open>z.group\<close>);
  (*what is printed of a family: its members by their names, those that define no constant
    among them; and of a concept: the instances that are declared of it*)
  val names = ["z.acg", "z.cmark", "z.comm_group", "z.group", "z.marked", "z.monoid", "z.pointed"];
  val _ = \<^assert> (Concept_Instance.names_of_family \<^context> "z" = names);
  val (_, printed) = capturing "z." (complaint thy) "print_instances_of_family z";
  val _ = \<^assert> (printed = [cat_lines names]);
  val _ =
    \<^assert> (Concept_Instance.names_of_concept \<^context> \<^const_name>\<open>comm_group\<close> =
      ["zadd", "zc2"]);
  val (msg, printed) = capturing "z" (complaint thy) "print_instances_of_concept comm_group";
  val _ = \<^assert> (msg = "no error" andalso printed = [cat_lines ["zadd", "zc2"]]);
\<close>

text \<open>A member whose term after = an if clause states continues the member of its family all
  the same: the term gives only what is not inherited.  Every value of the member agrees with
  those of zg, so the type layer keeps k.group = zg for this obligation alone
  (CONCEPT_DESIGN_C_INSTANCE.md 6.1): the try at the top closes the goal by the condition.\<close>

concept_family k

concept_instance k: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

concept_instance k: group = zg (transparent)
  if g: zg
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  .

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>k.group\<close> = \<^typ>\<open>int group\<close>);
  val _ = \<^assert> (destruction_names thy \<^const_name>\<open>k.group\<close> = ["g"]);
  val [{path, term, ...}] = sources thy \<^const_name>\<open>k.group\<close>;
  val _ = \<^assert> (path = [\<^const_name>\<open>group.monoid\<close>] andalso term aconv \<^term>\<open>k.monoid\<close>);
\<close>

lemma "group k.group \<longleftrightarrow> group zg" by (rule k.group)
lemma "group.inv k.group = uminus" by simp

ML \<open>
  (*the equation is kept, apart from the sources, without the premise of zg, a declared
    instance; simp does not use it*)
  val SOME eq = Concept_Type.whole_equation \<^context> \<^term>\<open>k.group\<close>;
  val _ = \<^assert> (Thm.prop_of eq aconv \<^prop>\<open>concept k.group \<Longrightarrow> k.group = zg\<close>);
  val _ =
    \<^assert> (is_none (try (Goal.prove \<^context> [] [] \<^prop>\<open>k.group = zg\<close>)
      (fn {context = ctxt, ...} => asm_full_simp_tac ctxt 1)));
\<close>

text \<open>The same beside another source, outside a family too.  The term may be opaque and the
  condition left out: the try at the top closes the goal by the fact of the term.\<close>

concept_instance kog: group
  where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"  inv = "uminus"
  by (auto simp: algebra_simps)

concept_family kw1

concept_instance kw1: monoid
  where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"
  by (auto simp: algebra_simps)

concept_instance kw1: group = kog
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  .

concept_instance kbes: group = kog
  where monoid = zint
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  .

ML \<open>
  val thy = \<^theory>;
  (*zint stays the only source*)
  val [{path, term, ...}] = sources thy \<^const_name>\<open>kbes\<close>;
  val _ = \<^assert> (path = [\<^const_name>\<open>group.monoid\<close>] andalso term aconv \<^term>\<open>zint\<close>);
\<close>

text \<open>A refinement beside a clause on a farther ancestor, its term not known to be of the
  refinement: the try at the top fails, and the equation says the bare group kcg that the
  construction rule leaves of zg, which the second stage closes.  Only commutativity is left.\<close>

concept_instance kcg: comm_group = zg
  where monoid = zint
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  apply (tactic \<open>without "Core_Test3.kcg"\<close>)
  by (auto simp: algebra_simps)

text \<open>A value of the member that differs from that of the term: no equation, and the axiom of
  the inverse is left.\<close>

concept_family kw2

concept_instance kw2: monoid
  where carrier = "UNIV :: int set"  mult = "\<lambda>x y. y + x"  one = "0"
  by (auto simp: algebra_simps)

concept_instance kw2: group = kog
  if g: kog
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  oops

text \<open>Members with parameters on a member with conditions: the try at the top closes the goal
  by the condition g, and of the statement on the member continued the condition closed is
  left.\<close>

concept_family kpar

concept_instance kpar: monoid
  where carrier = "H" (transparent)  mult = "monoid.mult G" (transparent)  one = "monoid.one G" (transparent)
  if G: "'a monoid"
    and closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult G x y \<in> H"
    and one_in: "monoid.one G \<in> H"
    and subset: "H \<subseteq> monoid.carrier G"
  for H :: "'a set"
  by (simp_all add: closed one_in subsetD[OF subset] monoid.assoc[OF G] monoid.unit[OF G])

concept_instance kpar: group = "group.sub G H"
  if g: "group.sub G H"
  for G H
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  oops

text \<open>A clause on a farther ancestor that gives the constant of the view it names says
  nothing either: the member continues the nearest member.  That member has a condition, so
  the command states that its concept holds of it; the second stage proves that by the rule
  of that member, whose condition is the fact of zg.\<close>

concept_instance k: "int marked"
  where monoid = k.monoid (transparent)  mark = "1" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val [{path, term, ...}] = sources thy \<^const_name>\<open>k.marked\<close>;
  val _ = \<^assert> (path = [\<^const_name>\<open>marked.group\<close>] andalso term aconv \<^term>\<open>k.group\<close>);
\<close>


section \<open>Members with parameters\<close>

concept_family s

concept_instance s: monoid
  where carrier = "H" (transparent)  mult = "monoid.mult G" (transparent)  one = "monoid.one G" (transparent)
  if G: "'a monoid"
    and closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult G x y \<in> H"
    and one_in: "monoid.one G \<in> H"
    and subset: "H \<subseteq> monoid.carrier G"
  for H :: "'a set"
  by (simp_all add: closed one_in subsetD[OF subset] monoid.assoc[OF G] monoid.unit[OF G])

text \<open>The member that is continued has conditions: that its concept holds of it is stated
  after the goal, which has it as a premise.  The part of the major parent is that member
  under this premise, so the user gets the two axioms of a group.  The statement is proved
  by the rule of that member in the second stage: of its conditions, the one that the
  simplifier does not close is left, after the axioms.
  The type of H is not written: it comes from the member that is continued, which takes the
  structure under the view of the major parent.\<close>

definition pick :: "'a \<Rightarrow> 'a" where "pick x = x"

ML \<open>
  (*the same declared with a value of inv that gives an equality: satisfies_concept_axioms states
    what the declaration without it states, the ancestor among it*)
  fun decl extra =
    "concept_instance s: group\n  where inv = \"group.inv G\" (transparent)" ^ extra ^ "\n" ^
    "  if G: \"'a group\"\n" ^
    "    and closed: \"\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult (group.monoid G) x y \<in> H\"\n" ^
    "    and one_in: \"monoid.one (group.monoid G) \<in> H\"\n" ^
    "    and inv_in: \"\<And>x. x \<in> H \<Longrightarrow> group.inv G x \<in> H\"\n" ^
    "    and subset: \"H \<subseteq> monoid.carrier (group.monoid G)\"\n" ^
    "  for H\n";
  val _ =
    \<^assert>
      (goals_of \<^theory>
          (decl "  inv = \"pick (group.inv G)\"" ^ "  by (simp add: pick_def)\n" ^
            "satisfies_concept_axioms") =
        goals_of \<^theory> (decl ""));
\<close>

concept_instance s: group
  where inv = "group.inv G" (transparent)
  if G: "'a group"
    and closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult (group.monoid G) x y \<in> H"
    and one_in: "monoid.one (group.monoid G) \<in> H"
    and inv_in: "\<And>x. x \<in> H \<Longrightarrow> group.inv G x \<in> H"
    and subset: "H \<subseteq> monoid.carrier (group.monoid G)"
  for H
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  apply (tactic \<open>under 2 \<^context>\<close>)
    apply (simp add: inv_in)
   apply (simp add: subsetD[OF subset] group.l_inv[OF G])
  by (simp add: closed)

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (const_type thy \<^const_name>\<open>s.group\<close> = \<^typ>\<open>'a group \<Rightarrow> 'a set \<Rightarrow> 'a group\<close>);
  val [{path, term, forward, ...}] = sources thy \<^const_name>\<open>s.group\<close>;
  val _ = \<^assert> (path = [\<^const_name>\<open>group.monoid\<close>]);
  (*the type layer has the implication from the instance to the member that it continues*)
  val _ = \<^assert> (is_some forward);
\<close>

lemma "concept (s.group G H) \<Longrightarrow> group.monoid (s.group G H) = s.monoid (group.monoid G) H"
  by simp
lemma "concept (s.group G H) \<Longrightarrow> group G" by (rule s.group.G)
lemma "group.inv (s.group G H) = group.inv G" by simp
lemma "monoid.carrier (group.monoid (s.group G H)) = H" by simp

text \<open>The constant of a member with parameters, by an abbreviation and by a notation, on the
  structure under the view at which the member takes it.\<close>

abbreviation sm where "sm G H \<equiv> s.monoid G H"
notation s.monoid ("subm'_of _ _" [1000, 1000] 999)

ML \<open>
  val thy = \<^theory>;
  fun new_member rhs =
    complaint thy ("concept_instance s: ptd_b\n  where monoid = \"" ^ rhs ^
      "\"  pb = \"monoid.one (group.monoid G)\"\n  if G: \"'a group\"\n  for H :: \"'a set\"");
  val _ = check (new_member "sm (group.monoid G) H") "no error";
  val _ = check (new_member "subm_of (group.monoid G) H") "no error";
  val _ =
    check (new_member "sm (group.monoid G) {}")
      ("Cannot define \"s.ptd_b\"⌂ with \"monoid = sm (group.monoid G) {}\". " ^
        "The monoid part of \"s.ptd_b\" must be \"s.monoid G H\"");
\<close>

text \<open>The constant up to eta, also by an abbreviation: its parameter is a function.\<close>

concept_family fe

concept_instance fe: monoid
  where carrier = "{f}" (transparent)  mult = "\<lambda>x y. x" (transparent)  one = "f" (transparent)
  for f :: "nat \<Rightarrow> nat"
  by auto

abbreviation fem where "fem f \<equiv> fe.monoid (\<lambda>x. f x)"

ML \<open>
  val thy = \<^theory>;
  fun new_member rhs =
    complaint thy ("concept_instance fe: ptd_b\n  where monoid = \"" ^ rhs ^
      "\"  pb = \"f\"\n  for f :: \"nat \<Rightarrow> nat\"");
  val _ = check (new_member "fe.monoid (\<lambda>x. f x)") "no error";
  val _ = check (new_member "fem f") "no error";
\<close>

text \<open>A member of a refinement with a condition defines its constant, of the type of the
  member that it continues.  What its concept says of its parent is said of that member,
  which is the premise.\<close>

concept_instance s: comm_group
  if G: "'a comm_group"
    and closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult (group.monoid G) x y \<in> H"
    and one_in: "monoid.one (group.monoid G) \<in> H"
    and inv_in: "\<And>x. x \<in> H \<Longrightarrow> group.inv G x \<in> H"
    and subset: "H \<subseteq> monoid.carrier (group.monoid G)"
  for H
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  apply (tactic \<open>under 1 \<^context>\<close>)
    apply (simp add: subsetD[OF subset] comm_group.comm[OF G])
   apply (simp add: closed)
  by (simp add: inv_in)

text \<open>The concept of this member has a refinement as its major parent, and the member
  continues the member of its type, s.group.  What the concept says of its parent, comm_group,
  is said of that member under the premise.  No rule on s.group G H gives comm_group (the parent
  rule of a refinement, acg ?S ==> comm_group ?S, is no rule on a particular structure).  So it
  is taken apart: commutativity is left, and no subgoal on a concept.\<close>

ML \<open>\<^assert> (not (Concept_Search.has_applicable_rule \<^context> []
  \<^prop>\<open>comm_group (s.group G H)\<close>))\<close>

concept_instance s: acg
  if G: "'a comm_group"
    and closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult (group.monoid G) x y \<in> H"
    and one_in: "monoid.one (group.monoid G) \<in> H"
    and inv_in: "\<And>x. x \<in> H \<Longrightarrow> group.inv G x \<in> H"
    and subset: "H \<subseteq> monoid.carrier (group.monoid G)"
  for H
  apply (tactic \<open>left (4, 0) \<^context>\<close>)
  oops

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (const_type thy \<^const_name>\<open>s.comm_group\<close> =
      \<^typ>\<open>'a group \<Rightarrow> 'a set \<Rightarrow> 'a group\<close>);
  val [{path = [], forward, ...}] = sources thy \<^const_name>\<open>s.comm_group\<close>;
  val _ = \<^assert> (is_some forward);
\<close>

lemma "concept (s.comm_group G H) \<Longrightarrow> comm_group (s.comm_group G H)"
  by (rule s.comm_group.of_concept)

text \<open>A clause on the major parent that gives the constant of the view on the parameters
  says nothing; the structure is written without the view of the major parent.  The concept
  has no axiom of its own, and its part is the member under the premise: only the statement
  on that member is left.\<close>

concept_instance s: "'a marked"
  where group = "s.group G H" (transparent)  mark = "monoid.one (group.monoid G)" (transparent)
  if G: "'a group" and sub: "group (s.group G H)"
  for H
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val [{path, ...}] = sources thy \<^const_name>\<open>s.marked\<close>;
  val _ = \<^assert> (path = [\<^const_name>\<open>marked.group\<close>]);
\<close>

text \<open>In the term of such a clause a structure stands with the view of the major parent
  under which the member that is continued takes it, or without it.\<close>

concept_instance s: "'a tagged"
  where monoid = "s.monoid (group.monoid G) H" (transparent)  tag = "0" (transparent)
  if G: "'a group" and sub: "monoid (s.monoid (group.monoid G) H)"
  for H
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (const_type thy \<^const_name>\<open>s.tagged\<close> = \<^typ>\<open>'a group \<Rightarrow> 'a set \<Rightarrow> 'a tagged\<close>);
\<close>

text \<open>The views over a structure may be written as a composite name: marked.monoid G is
  group.monoid (marked.group G).\<close>

concept 'a mtag = "'a monoid" + mtg :: nat

concept_instance s: "'a mtag"
  where monoid = "s.monoid (marked.monoid G) H" (transparent)  mtg = "0" (transparent)
  if G: "'a marked" and sub: "monoid (s.monoid (group.monoid (marked.group G)) H)"
  for H
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (const_type thy \<^const_name>\<open>s.mtag\<close> = \<^typ>\<open>'a marked \<Rightarrow> 'a set \<Rightarrow> 'a mtag\<close>);
\<close>

text \<open>The type of a for variable comes from the member that is continued alone, which takes
  the structure under the view.  The proofs are not finished here.\<close>

concept_instance s: "'a pointed"
  where monoid = "s.monoid G H" (transparent)  pt = "monoid.one (group.monoid G)" (transparent)
  if G: "'a group"
  for H
  apply (tactic \<open>mentions \<^context> "monoid (s.monoid (group.monoid G) H)"\<close>)
  oops

text \<open>A member that defines no constant, on a member with a condition: the context assumes
  concept of that member, by which the second stage proves what the concept says of its
  parent; the axiom of the refinement is left.\<close>

concept_instance s: comm_monoid
  for G :: "'a group" and H
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  oops

text \<open>A member whose condition is the member it continues, on a member with a condition: the
  goal is said of the instance under the premise on that member.  No rule gives it, so it is
  taken apart: what it says of its parent is the condition, which the second stage proves, as
  it proves the statement on that member; the axiom of the refinement is left, under the
  premise.\<close>

concept_instance s: comm_monoid
  if m: "s.monoid G H"
  for G H
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  apply (tactic \<open>without "Core_Test3.s.comm_monoid"\<close>)
  apply (tactic \<open>mentions \<^context> "monoid (s.monoid G H)"\<close>)
  oops


section \<open>A member without a condition on a member with one\<close>

concept_family t

concept_instance t: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  if pos: "(0::int) \<le> 1"
  by (auto simp: algebra_simps)

text \<open>The statement on the member that is continued is proved in the second stage by the
  rule of that member, whose condition the simplifier closes.  The axiom on the inverse is left
  (the other, on UNIV, has become True), and after it the equation of rewrites that is kept.
  The other equation is redundant: the context that judges it has the implication from the
  instance to that member.  The equation that is kept is stored on that member.\<close>

concept_instance t: group
  where inv = "uminus" (transparent)
  rewrites d: "dbl (group.monoid t.group) x = 2 * x"
    and "monoid.one (group.monoid t.group) = monoid.one t.monoid"
  apply (tactic \<open>left (2, 0) \<^context>\<close>)
  apply (tactic \<open>under 2 \<^context>\<close>)
  by (auto simp: dbl_def)

lemma "dbl t.monoid y = 2 * y" by (rule t.group.d)
text \<open>the instance has no condition, and the type layer has the implication: the equation
  of its part has no premise\<close>
lemma "group.monoid t.group = t.monoid" by simp

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (length (Global_Theory.get_thms thy "Core_Test3.t.group.rewrites") = 1);
  val [{forward, ...}] = sources thy \<^const_name>\<open>t.group\<close>;
  val _ = \<^assert> (is_some forward);
\<close>


section \<open>A member that defines no constant, on a member with a condition\<close>

concept_family c

concept_instance c: monoid
  where carrier = "{0..n}" (transparent)  mult = "max" (transparent)  one = "0" (transparent)
  if nonneg: "0 \<le> n"
  for n :: int
  using nonneg by (auto simp: max_def)

definition top :: "int monoid \<Rightarrow> int"
  where "top M = (if 0 \<in> monoid.carrier M then 1 else 0)"

text \<open>The obligation is under the premise that the member holds, and so are the fact and
  the equation of rewrites.  What the concept says of its parent is proved in the second
  stage from that premise.\<close>

concept_instance c: comm_monoid
  rewrites top: "top (c.monoid n) = 1"
  for n
  apply (tactic \<open>left (2, 0) \<^context>\<close>)
   apply (simp add: max.commute)
  using c.monoid.nonneg[OF \<open>concept (c.monoid n)\<close>] by (simp add: top_def)

lemma "concept (c.monoid m) \<Longrightarrow> comm_monoid (c.monoid m)" by (rule c.comm_monoid)
lemma "concept (c.monoid m) \<Longrightarrow> top (c.monoid m) = 1" by (rule c.comm_monoid.top)
lemma "concept (c.monoid 5) \<Longrightarrow> top (c.monoid 5) = 1" by simp

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (not (Sign.declared_const thy "Core_Test3.c.comm_monoid"));
  val _ = \<^assert> (Thm.nprems_of @{thm c.comm_monoid} = 1);
  val _ = \<^assert> (forall (null o Thm.hyps_of) @{thms c.comm_monoid c.comm_monoid.top});
  val _ = \<^assert> (length (Global_Theory.get_thms thy "Core_Test3.c.comm_monoid.rewrites") = 1);
\<close>


section \<open>The complaints\<close>

concept_family y
concept_family v
concept_family w
concept_family u
concept_family q

concept_instance y: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  by (auto simp: algebra_simps)

text \<open>the part of the major parent from elsewhere\<close>
concept_instance v: "int group"
  where monoid = zint (transparent)  inv = "uminus" (transparent)
  by (auto simp: zint)

concept_instance u: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

concept_instance natm: monoid
  where carrier = "UNIV :: nat set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

text \<open>the view of monoid from elsewhere, that of group by values of its own\<close>
concept_instance q: "int marked"
  where monoid = zint (transparent)  inv = "uminus" (transparent)  mark = "0" (transparent)
  by (auto simp: zint)

ML \<open>
  val thy = \<^theory>;
  fun error_in opening s = complaint thy (opening ^ "\nconcept_instance " ^ s);
  fun error_of s = complaint thy ("concept_instance " ^ s);

  (*a member is declared once, also one that defines no constant*)
  val _ = check (error_of "z: group where inv = \"uminus\"")
    "Cannot define \"z.group\"⌂ because it has already been defined";
  val _ = check (error_of "z: comm_group")
    "Cannot define \"z.comm_group\"⌂ because it has already been defined";

  (*no member below a member that provides its view*)
  val _ = check (error_of ("y: monoid" ^ fields))
    "Cannot define \"y.monoid\"⌂ because \"y.group\" has already provided \"monoid\"";

  (*a view that only a deeper member provides: a second branch from it, and a refinement on
    it*)
  val _ = check (error_of "y: pointed where pt = \"0\"")
    ("Cannot define \"y.pointed\"⌂. You must define \"y.monoid\" before \"y.group\" to serve " ^
      "as the common base of \"y.pointed\" and \"y.group\"");
  val _ = check (error_of "y: comm_monoid")
    ("Cannot define \"y.comm_monoid\"⌂. You must define \"y.monoid\" before \"y.group\" to " ^
      "serve as the common base of \"y.comm_monoid\" and \"y.group\"");

  (*a refinement in a family without the member of its type*)
  val _ = check (error_of "w: comm_group")
    ("Cannot define \"w.comm_group\"⌂ because the family \"w\" has no \"w.group\" yet. " ^
      "Please define \"w.group\" first");

  (*a view that a member has from elsewhere by a clause whose path walks the major chain only*)
  val _ = check (error_of "v: pointed where pt = \"0\"")
    ("Cannot define \"v.pointed\"⌂ because \"v.group\"⌂ takes its monoid part from \"zint\", " ^
      "but the monoid part must be \"v.monoid\" so that \"v.pointed\" can share it\n" ^
      "You must define \"v.monoid\" first, and then define \"v.group\" without " ^
      "\"monoid = zint\": \"v.group\" will then take its monoid part from \"v.monoid\"");

  (*the marks: at the new member, and at the member that has the view from elsewhere*)
  val _ =
    \<^assert> (places_of (error_of "v: pointed where pt = \"0\"") =
      ["1"] @ defined_at thy \<^const_name>\<open>v.group\<close>);
  val _ =
    \<^assert> (places_of (error_of "q: pointed where pt = \"0\"") =
      ["1"] @ defined_at thy \<^const_name>\<open>q.marked\<close>);
  (*the same by a farther ancestor; a view above the one given so is the member's own*)
  val _ = check (error_of "q: pointed where pt = \"0\"")
    ("Cannot define \"q.pointed\"⌂ because \"q.marked\"⌂ takes its monoid part from \"zint\", " ^
      "but the monoid part must be \"q.monoid\" so that \"q.pointed\" can share it\n" ^
      "You must define \"q.monoid\" first, and then define \"q.marked\" without " ^
      "\"monoid = zint\": \"q.marked\" will then take its monoid part from \"q.monoid\"");
  val _ = check (error_of "q: comm_group")
    ("Cannot define \"q.comm_group\"⌂. You must define \"q.group\" before \"q.marked\" to " ^
      "serve as the common base of \"q.comm_group\" and \"q.marked\"");

  (*the parameters are those of the member that is continued*)
  val _ = check (error_of "s: \"'a pointed\" where pt = \"monoid.one G\" for G H K")
    ("Cannot define \"s.pointed\"⌂: it must take its monoid part from \"s.monoid\", so it " ^
      "must have the same parameters in the same order\n" ^
      "  \"s.monoid\" has the parameters \"G\", \"H\"\n" ^
      "  \"s.pointed\" has the parameters \"G\", \"H\", \"K\"");
  val _ = check (error_of "s: \"'a pointed\" where pt = \"monoid.one G\" for H G")
    ("Cannot define \"s.pointed\"⌂: it must take its monoid part from \"s.monoid\", so it " ^
      "must have the same parameters in the same order\n" ^
      "  \"s.monoid\" has the parameters \"G\", \"H\"\n" ^
      "  \"s.pointed\" has the parameters \"H\", \"G\"");
  val _ = check (error_of "c: \"int pointed\" where pt = \"0\" for m")
    ("Cannot define \"c.pointed\"⌂: it must take its monoid part from \"c.monoid\", so it " ^
      "must have the same parameter\n" ^
      "  \"c.monoid\" has the parameter \"n\"\n" ^
      "  \"c.pointed\" has the parameter \"m\"");
  val _ = check (error_of "u: \"int pointed\" where pt = \"0\" for n :: nat")
    ("Cannot define \"u.pointed\"⌂: it must take its monoid part from \"u.monoid\", so it " ^
      "must have no parameters\n" ^
      "  \"u.monoid\" has no parameters\n" ^
      "  \"u.pointed\" has the parameter \"n\"");
  val _ = check (error_of "c: \"int pointed\" where pt = \"0\"")
    ("Cannot define \"c.pointed\"⌂: it must take its monoid part from \"c.monoid\", so it " ^
      "must have the same parameter\n" ^
      "  \"c.monoid\" has the parameter \"n\"\n" ^
      "  \"c.pointed\" has no parameters");

  (*the parameters are judged before a clause whose path walks the major chain only*)
  val _ =
    check
      (error_of
        ("s: \"'a pointed\" where monoid = \"s.monoid G H\"  pt = \"monoid.one G\" " ^
          "if G: \"'a monoid\" for K :: \"'a set\""))
      ("Cannot define \"s.pointed\"⌂: it must take its monoid part from \"s.monoid\", so it " ^
        "must have the same parameters in the same order\n" ^
        "  \"s.monoid\" has the parameters \"G\", \"H\"\n" ^
        "  \"s.pointed\" has the parameters \"G\", \"K\"");

  (*a clause whose path walks the major chain only and gives the view anything but its constant
    on the parameters*)
  val _ = check (error_of "u: \"int pointed\" where monoid = zint  pt = \"0\"")
    ("Cannot define \"u.pointed\"⌂ with \"monoid = zint\". The monoid part of \"u.pointed\" " ^
      "must be \"u.monoid\"");
  val _ =
    check
      (error_of
        ("s: \"'a pointed\" where monoid = \"s.monoid G UNIV\"  pt = \"monoid.one G\" " ^
          "if G: \"'a monoid\" for H :: \"'a set\""))
      ("Cannot define \"s.pointed\"⌂ with \"monoid = s.monoid G UNIV\". The monoid part of " ^
        "\"s.pointed\" must be \"s.monoid G H\"");
  (*the term is read as any term is: a view that does not fit the parameter is the type error
    of Isabelle*)
  val _ =
    \<^assert> (String.isPrefix "Type unification failed"
      (#1 (marks (error_of
        ("s: \"'a pointed\" where monoid = \"s.monoid (cmark.monoid G) H\"  " ^
          "pt = \"monoid.one (group.monoid G)\" if G: \"'a group\" for H")))));
  (*the view that the path names has no constant of its own: the member that is continued is
    named*)
  val _ = check (error_of "u: \"int marked\" where group = zg  mark = \"0\"")
    ("Cannot define \"u.marked\"⌂ with \"group = zg\". The monoid part of \"u.marked\" " ^
      "must be \"u.monoid\"");

  (*a farther ancestor: the member that is continued is named, not the view of the path*)
  val _ = check (error_of "y: \"int marked\" where monoid = zint  mark = \"0\"")
    ("Cannot define \"y.marked\"⌂ with \"monoid = zint\". The group part of " ^
      "\"y.marked\" must be \"y.group\"");
  (*what names no constant is not read as a term: the error of Isabelle, which comes out of
    the parallel reading of the term*)
  val _ = check (error_of "u: \"int pointed\" where monoid = z.comm_group  pt = \"0\"")
    "Undefined constant: \"z.comm_group\"";

  (*the types of the member that is continued do not fit: the text of the type layer*)
  val _ = check (error_of "u: \"nat group\" where inv = \"\<lambda>x. x\"")
    (cat_lines
      ["Cannot define \"u.group\"⌂: its monoid part must equal u.monoid, but:",
       "  u.monoid :: \"int monoid\"", "  the monoid part of u.group :: \"nat monoid\"",
       "Please check your type declarations"]);
  (*the same where a type is left open, before a clause whose path walks the major chain only
    is judged; and for a member that defines no constant*)
  val _ = check (error_of "u: group where monoid = zint  inv = \"\<lambda>x::nat. x\"")
    (cat_lines
      ["Cannot define \"u.group\"⌂: its monoid part must equal u.monoid, but:",
       "  u.monoid :: \"int monoid\"", "  the monoid part of u.group :: \"nat monoid\"",
       "Please check your type declarations"]);
  val _ = check (error_of "u: \"nat comm_monoid\"")
    (cat_lines
      ["Cannot define \"u.comm_monoid\"⌂: its monoid part must equal u.monoid, but:",
       "  u.monoid :: \"int monoid\"", "  the monoid part of u.comm_monoid :: \"nat monoid\"",
       "Please check your type declarations"]);
  (*the types of the parameters do not fit: no clause whose path walks the major chain only
    is blamed*)
  val _ =
    check
      (error_of
        ("s: \"'a pointed\" where monoid = \"s.monoid G H\"  pt = \"monoid.one G\" " ^
          "if G: \"'a monoid\" for H :: \"'a list\""))
      (cat_lines
        ["Cannot define \"s.pointed\"⌂: its monoid part must equal s.monoid, but:",
         "  s.monoid :: \"'a monoid \<Rightarrow> 'a set \<Rightarrow> 'a monoid\"",
         "  the monoid part of s.pointed :: \"'a monoid \<Rightarrow> 'a list \<Rightarrow> 'a monoid\"",
         "Please check your type declarations"]);

  (*a value that differs from that of the member that is continued is no error: concept_instance
    asks for the equality of the two alone; also for a member that defines no constant*)
  val _ = check (the_goal thy "u: group where one = \"1\"  inv = \"uminus\"") "0 = 1";
  val _ = check (the_goal thy "u: comm_monoid where one = \"1\"") "0 = 1";

  (*others = t whose field at a path of the concept has another type: the declaration is read
    without what the paths say of the types, and the type layer reports the field*)
  val _ = check (error_of "e: group where inv = \"uminus :: int \<Rightarrow> int\"  others = natle")
    ("The component \"carrier\"⌂ of \"e\" expects type \"int set\", but the assigned value " ^
      "\"carrier\<^bsub>natle\<^esub>\" has type \"nat set\"");

  (*a member by = t, where t is of another type than the member that is continued and gives
    no field that this member does not: t is as if it were not written*)
  val _ = check (error_of "u: comm_monoid = natm") "no error";
  (*= t where the member that is continued gives every field: a t that is no structure is
    refused all the same.  int reads as HOL's function int*)
  val _ = check (error_of "y: comm_group = int")
    ("The component \"others\"⌂ of \"y.comm_group\" expects a concept type, but the " ^
      "assigned value \"int\" has type \"nat \<Rightarrow> int\"");
  (*nothing is printed of a family without members*)
  val _ = \<^assert> (null (Concept_Instance.names_of_family \<^context> "w"));
  (*what a finished declaration of a member that defines no constant prints, through the
    command*)
  val (msg, printed) =
    capturing "Defined" (complaint thy)
      ("declare [[show_results]]\nconcept_instance u: comm_monoid\n" ^
        "  by (auto simp: u.monoid algebra_simps)");
  val _ = check msg "no error";
  val _ = check (cat_lines printed) (cat_lines
      ["Defined no new constant: comm_monoid shares the type of monoid, so the existing " ^
         "u.monoid is used",
       "Proved the concept fact",
       "  u.comm_monoid: Core_Test3.comm_monoid u.monoid"]);

  (*an instance in a concept by the name of a family is no member of it*)
  val _ =
    check (error_in "context group begin" ("z: monoid" ^ fields))
      "no error";
\<close>

section \<open>The names of instances and families\<close>

text \<open>An instance that is no member of a family has no name of a concept, in a concept or not,
  whether the concept is related to it or not (the theory of the concept marked).  So the name of
  the view of a major parent or a composite name, which an instance in a concept would take as a
  constant under the name of the concept, is refused before Concept_Package.check_constant, which
  refuses the name of a component of the concept (Core_Test2, Core_Test_Reasoner).\<close>

ML \<open>
  val thy = \<^theory>;
  fun error_of s = complaint thy ("concept_instance " ^ s);
  val fields = " where carrier = \"UNIV :: int set\"  mult = \"(+)\"  one = \"0\"";
  val _ = check (error_of ("(in marked) group: monoid" ^ fields))
    "You cannot name an instance as \"group\"⌂ as it is the name of a concept";
  val _ = check (error_of ("(in marked) monoid: monoid" ^ fields))
    "You cannot name an instance as \"monoid\"⌂ as it is the name of a concept";
  val _ = check (error_of ("(in marked) marked: monoid" ^ fields))
    "You cannot name an instance as \"marked\"⌂ as it is the name of a concept";
  val _ = check (error_of ("tagged: monoid" ^ fields))
    "You cannot name an instance as \"tagged\"⌂ as it is the name of a concept";
  val _ = check (error_of ("(in marked) free: monoid" ^ fields)) "no error";
  val _ = check (complaint thy "concept_family monoid")
    "You cannot name a family as \"monoid\"⌂ as it is the name of a concept";
  val _ = check (complaint thy "concept_family zfree") "no error";
\<close>


section \<open>private and qualified\<close>

text \<open>Neither is ever ignored: the theory and the block of a concept have no local scope, as the
  block of a locale has none, and Isabelle complains; an unnamed context has one, where the
  command is refused, also inside the block of a concept.\<close>

ML \<open>
  val thy = \<^theory>;
  val fields =
    " where carrier = \"UNIV :: int set\" (transparent)  mult = \"(+)\" (transparent)  one = \"0\" (transparent)";
  val no_scope = "Missing local scope -- cannot restrict name space accesses\226\140\130";
  val _ = check (complaint thy ("private concept_instance p1: monoid" ^ fields)) no_scope;
  val _ = check (complaint thy ("qualified concept_instance p2: monoid" ^ fields)) no_scope;
  val _ = check (complaint thy "private concept_instance (in group) p3: group = \"\<S>\"") no_scope;
  val _ =
    check (complaint thy "context group begin\nqualified concept_instance p4: group = \"\<S>\"")
      no_scope;
  val _ =
    check
      (complaint thy
        "context group begin\ncontext begin\nprivate concept_instance p5: group = \"\<S>\"")
      "concept_instance\226\140\130 cannot be used inside an unnamed context";
\<close>


section \<open>The names of the major chain on the left of where\<close>

text \<open>A farther ancestor: its name alone, or the path through the names between, gives the
  same part, here the monoid part from zint.  The user proves the axiom of a group on the
  inverse; the other, on UNIV, has become True.\<close>

concept_instance mk1: "int marked"
  where monoid = zint (transparent)  inv = "uminus" (transparent)  mark = "0" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by (auto simp: zint)

concept_instance mk2: "int marked"
  where group.monoid = zint (transparent)  inv = "uminus" (transparent)  mark = "0" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by (auto simp: zint)

lemma "marked.monoid mk1 = zint" by simp
lemma "marked.monoid mk2 = zint" by simp

text \<open>A name reached through a refinement: on cmark, whose major parent comm_group is a
  refinement of group, comm_group and group name the same part.  Each instance is on a group
  of its own, which nothing else here says commutes: the user proves that it does.\<close>

concept_instance zh1: "int group"
  where monoid = zint (transparent)  inv = "uminus" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by simp_all

concept_instance zh2: "int group"
  where monoid = zint (transparent)  inv = "uminus" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by simp_all

concept_instance cmk1: "int cmark"
  where comm_group = zh1 (transparent)  cm = "0" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

concept_instance cmk2: "int cmark"
  where group = zh2 (transparent)  cm = "0" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

text \<open>Two such clauses of the same value: the source is the one of the fewest steps along the
  major chain, in either order; the other is only compared.  That zh1 commutes is known since
  cmk1: nothing is left.\<close>

concept_instance cmk3: "int cmark"
  where comm_group = zh1 (transparent)  group = zg2 (transparent)  cm = "0" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance cmk4: "int cmark"
  where group = zg2 (transparent)  comm_group = zh1 (transparent)  cm = "0" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  fun the_source c =
    (case sources thy c of
      [{path, term, ...}] => (path, term)
    | _ => error ("Not one source: " ^ c));
  val _ =
    \<^assert> (the_source \<^const_name>\<open>mk1\<close> = the_source \<^const_name>\<open>mk2\<close>);
  fun at_comm_group t = ([\<^const_name>\<open>cmark.comm_group\<close>], t);
  val _ = \<^assert> (the_source \<^const_name>\<open>cmk1\<close> = at_comm_group \<^term>\<open>zh1\<close>);
  val _ = \<^assert> (the_source \<^const_name>\<open>cmk2\<close> = at_comm_group \<^term>\<open>zh2\<close>);
  val _ =
    [\<^const_name>\<open>cmk3\<close>, \<^const_name>\<open>cmk4\<close>]
    |> List.app (fn c => \<^assert> (the_source c = at_comm_group \<^term>\<open>zh1\<close>));
\<close>

text \<open>The right side is a term: the host, or its view written out, gives the same.\<close>

context group begin
concept_instance same5: "'a group"
  where monoid = "group.monoid \<S>" (transparent)  inv = "group.inv \<S>" (transparent)
  apply (tactic \<open>left (2, 0) \<^context>\<close>)
  by (simp_all add: group.inv_closed group.l_inv group_axiom)
end

ML \<open>
  val thy = \<^theory>;
  val [s, s5] = map (sources thy) [\<^const_name>\<open>group.same\<close>, \<^const_name>\<open>group.same5\<close>];
  val _ =
    \<^assert>
      (map #path s = map #path s5 andalso eq_list (op aconv) (map #term s, map #term s5));
\<close>

text \<open>A view without a major parent has no such name; super is no name at all.\<close>

ML \<open>
  val thy = \<^theory>;
  val _ = check (complaint thy "concept_instance nm: \"int monoid\" where monoid = zint")
    ("The concept \"monoid\" has no component named \"monoid\"⌂\n" ^
      "Its components are \"carrier\", \"mult\", \"one\"");
  val _ =
    check
      (complaint thy "concept_instance ns: \"int group\" where super = zint  inv = \"uminus\"")
      ("The concept \"group\" has no component named \"super\"⌂\n" ^
        "Its components are \"carrier\", \"mult\", \"one\", \"inv\"; its base is named " ^
        "\"monoid\"");
\<close>

text \<open>Of the clauses of a member that walk the major chain only, the complaint names the one
  of the fewest steps that gives the view, in either order; of equal ones, the first
  written.\<close>

concept_family na
concept_family nb
concept_family nc

concept_instance na: "int marked"
  where monoid = zint (transparent)  group = v.group (transparent)  mark = "0" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance nb: "int marked"
  where group = v.group (transparent)  monoid = zint (transparent)  mark = "0" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance nc: "int marked"
  where group.monoid = zint (transparent)  monoid = zint (transparent)  inv = "uminus" (transparent)  mark = "0" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by (auto simp: zint)

ML \<open>
  val thy = \<^theory>;
  fun taken a t clause =
    "Cannot define \"" ^ a ^ ".pointed\"⌂ because \"" ^ a ^ ".marked\"⌂ takes its monoid part " ^
      "from \"" ^ t ^ "\", but the monoid part must be \"" ^ a ^ ".monoid\" so that \"" ^ a ^
      ".pointed\" can share it\nYou must define \"" ^ a ^ ".monoid\" first, and then define \"" ^
      a ^ ".marked\" without \"" ^ clause ^ "\": \"" ^ a ^ ".marked\" will then take its monoid " ^
      "part from \"" ^ a ^ ".monoid\"";
  fun pointed a = complaint thy ("concept_instance " ^ a ^ ": pointed where pt = \"0\"");
  val _ = check (pointed "na") (taken "na" "v.group" "group = v.group");
  val _ = check (pointed "nb") (taken "nb" "v.group" "group = v.group");
  val _ = check (pointed "nc") (taken "nc" "zint" "group.monoid = zint");
\<close>


section \<open>A member of a concept with no_type_reuse\<close>

text \<open>Such a concept owns its type though it stores no field of its own: its member in a
  family defines a constant of that type on the member of its major parent, where the member
  of a refinement of the same shape, without a condition, defines none: its fact is said of
  the member of its major parent.\<close>

concept (no_type_reuse) 'a nmon = "'a monoid" + assumes nmon_one: "one \<in> carrier"
concept 'a rmon = "'a monoid" + assumes rmon_one: "one \<in> carrier"

concept_family nr

concept_instance nr: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

concept_instance nr: nmon
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance nr: rmon
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (\<^typ>\<open>int nmon\<close> <> \<^typ>\<open>int monoid\<close>);
  val _ = \<^assert> (const_type thy \<^const_name>\<open>nr.nmon\<close> = \<^typ>\<open>int nmon\<close>);
  val _ = \<^assert> (not (Sign.declared_const thy "Core_Test3.nr.rmon"));
  val _ = \<^assert> (members thy "nr" = ["nr.monoid", "nr.nmon", "nr.rmon"]);
\<close>

lemma "nmon nr.nmon" by (rule nr.nmon)
lemma "nmon.monoid nr.nmon = nr.monoid" by simp
lemma "rmon nr.monoid" by (rule nr.rmon)


section \<open>The table of the members\<close>

text \<open>The command enters each member of a family into the table of the type layer by its name
  as written: with its own constant, or with the constant of the member that it continues, and
  with the clauses of its declaration whose path walks the major chain only, as written.  An
  instance in no family is not entered.\<close>

ML \<open>
  val thy = \<^theory>;
  fun head name = Option.map #head (Concept_Type.get_member thy name);
  fun major_clauses name = Option.map #major_clauses (Concept_Type.get_member thy name);
  val _ = \<^assert> (head "z.monoid" = SOME (Concept_Type.Own \<^const_name>\<open>z.monoid\<close>));
  val _ =
    \<^assert> (head "z.comm_group" = SOME (Concept_Type.Continued \<^const_name>\<open>z.group\<close>));
  val _ = \<^assert> (head "nr.rmon" = SOME (Concept_Type.Continued \<^const_name>\<open>nr.monoid\<close>));
  val _ = \<^assert> (major_clauses "v.group" = SOME [(["monoid"], "zint")]);
  val _ = \<^assert> (major_clauses "z.monoid" = SOME []);
  val _ = \<^assert> (is_none (Concept_Type.get_member thy "natm.monoid"));
  val _ =
    \<^assert> (Concept_Type.members thy |> forall (fn (_, {family, ...}) =>
      Concept_Instance.is_family thy family));
\<close>


section \<open>A rewriting judged on its whole left side\<close>

text \<open>Every equation of rewrites is judged on its whole left side as it is stored, the arguments
  of its head rewritten, whichever instance it speaks of (CONCEPT_DESIGN_C_INSTANCE.md 8.2,
  16.7).  The selector Simpset brings both sides into their form: the same term is redundant,
  the approved warning.  Else an equation of the type layer that takes the left side at its
  head, or at its head applied to its first arguments, to a term of another form is a conflict,
  refused in both modes, also where the premises of that equation cannot be closed; the second
  line names where that equation comes from: a clause of the declaration as written, at the
  clause; another instance, at its declaration; or a concept, at its declaration.  Else the
  equation is kept: a view without a source among them, under premises or not, and a left side
  that another equation of rewrites rewrites.  An item that is not an equation under premises is
  refused before all this, and a concept fact inside a conjunction is reported before it.\<close>

definition under :: "'a group \<Rightarrow> 'a monoid" where "under G = group.monoid G"

text \<open>a concept whose header gives the monoid part of a view as a whole: a projection
  equation\<close>
concept 'a gview = mpart: "'a monoid" + gpart: "'a group" where monoid = mpart

text \<open>one whose header gives a view of a view with a qualifier: a clause hp.part of an instance
  is a source at the upper name of that view\<close>
concept 'a hview = mp: "'a monoid" + hp: "'a holder" where part = mp

ML \<open>
  val thy = \<^theory>;
  fun declaration opening concept clauses eq =
    opening ^ "concept_instance e: " ^ concept ^ clauses ^ "\n  rewrites \"" ^ eq ^ "\"";
  fun declared opening concept clauses = complaint thy o declaration opening concept clauses;
  val group_fields = fields ^ "  inv = \"uminus\" (transparent)";
  val on_ints = declared "" "\"int group\"" group_fields;
  (*the same, with a check that n subgoals are left, none of them on a concept*)
  fun leaves n eq =
    complaint thy (declaration "" "\"int group\"" group_fields eq ^
      "\n  apply (tactic \<open>left (" ^ string_of_int n ^ ", 0) \<^context>\<close>)");
  val zint_clauses = " where monoid = zint (transparent)  inv = \"uminus\" (transparent)";
  val on_zint = declared "" "\"int group\"" zint_clauses;
  val on_marked = declared "" "\"int marked\"" " where monoid = zint (transparent)  inv = \"uminus\" (transparent)  mark = \"0\" (transparent)";
  val on_leaves = declared "" "\"int monoid\"" " where carrier = \"UNIV\" (transparent)  mult = \"(+)\" (transparent)  one = \"0\" (transparent)";
  fun on_param eq =
    complaint thy ("concept_instance e: \"'a group\" where monoid = \"group.monoid K\" (transparent)  inv = \"group.inv K\" (transparent)\n\
      \  rewrites \"" ^ eq ^ "\"\n  if K: \"'a group\"");
  (*the warnings on rewritings of f x, where it gives no error*)
  fun warned f x =
    let val (msg, warnings) = capturing "The rewriting" f x
    in (check msg "no error"; cat_lines warnings) end;
  fun redundant eq = "The rewriting \"" ^ eq ^ "\"⌂ is redundant and thus ignored";
  fun conflict eq existing origin =
    "The rewriting \"" ^ eq ^ "\"⌂ conflicts with the existing rewriting \"" ^ existing ^ "\"\n\
    \The existing rewriting comes from " ^ origin;

  (*redundant: the source of the view, also through several views and a composite name, also
    under a condition; the source of another instance; a field, also a function applied to its
    arguments, and up to eta; a left side that another equation of rewrites rewrites; a nested
    instance; a member that defines no constant, whose structure term is the member that it
    continues*)
  val _ = check (warned on_zint "group.monoid e = zint") (redundant "group.monoid e = zint");
  val _ =
    check (warned on_marked "group.monoid (marked.group e) = zint")
      (redundant "group.monoid (marked.group e) = zint");
  val _ = check (warned on_marked "marked.monoid e = zint") (redundant "marked.monoid e = zint");
  val _ =
    check (warned on_param "group.monoid (e K) = group.monoid K")
      (redundant "group.monoid (e K) = group.monoid K");
  val _ = check (warned on_ints "group.monoid zh2 = zint") (redundant "group.monoid zh2 = zint");
  val _ = check (warned on_leaves "monoid.carrier e = UNIV") (redundant "monoid.carrier e = UNIV");
  val _ =
    check (warned on_leaves "monoid.mult e x y = x + y") (redundant "monoid.mult e x y = x + y");
  (*up to eta, either way round*)
  val _ =
    check (warned on_leaves "monoid.mult e = (\<lambda>x y. x + y)")
      (redundant "monoid.mult e = (\<lambda>x y. x + y)");
  val on_long_leaves =
    declared "" "\"int monoid\"" (" where carrier = \"UNIV\" (transparent)  " ^
      "mult = \"\<lambda>x y. x + y\" (transparent)  one = \"0\" (transparent)");
  val _ = check (warned on_long_leaves "monoid.mult e = (+)") (redundant "monoid.mult e = (+)");
  val _ = check (warned on_ints "dbl zr x = 2 * x") (redundant "dbl zr x = 2 * x");
  (*left out: the axioms of a group but the three on UNIV, and no obligation on the equation*)
  val _ = check (leaves 4 "group.monoid zh2 = zint") "no error";
  val _ =
    check
      (warned (complaint thy)
        "concept_instance (in group) sub9: group = \"\<S>\" (transparent)\n\
        \  rewrites \"group.monoid (group.sub9 \<S>) = group.monoid \<S>\"")
      (redundant "group.monoid (group.sub9 \<S>) = group.monoid \<S>");
  val _ =
    check
      (warned (complaint thy)
        "concept_instance t: comm_group\n  rewrites \"group.monoid t.group = t.monoid\"")
      (redundant "group.monoid t.group = t.monoid");

  (*a conflict with a clause of the declaration: the clause as written, at the clause.  One that
    walks the major chain, at the last name of its path; in strict mode the same*)
  val zr_conflict = conflict "group.monoid e = zr" "group.monoid e = zint" "\"monoid = zint\"⌂";
  val msg = on_zint "group.monoid e = zr";
  val _ = check msg zr_conflict;
  val _ = \<^assert> (places_of msg = ["2", "1"]);
  val _ =
    check (declared "declare [[concept_strict_mode]]\n" "\"int group\"" zint_clauses
      "group.monoid e = zr") zr_conflict;
  (*the existing rewriting prints without the view that reading puts back*)
  val _ =
    check (on_marked "group.monoid (marked.group e) = zr")
      (conflict "group.monoid (marked.group e) = zr" "group.monoid e = zint"
        "\"monoid = zint\"⌂");
  (*the path as written, not the view*)
  val _ =
    check (declared "" "\"int cmark\"" " where group = zh2 (transparent)  cm = \"0\" (transparent)" "cmark.comm_group e = zg2")
      (conflict "cmark.comm_group e = zg2" "cmark.comm_group e = zh2" "\"group = zh2\"⌂");
  (*a view with a qualifier given as a whole*)
  val _ =
    check
      (declared "" "holder" " where carrier = \"UNIV :: int set\" (transparent)  part = zint (transparent)" "holder.part e = zr")
      (conflict "holder.part e = zr" "part\<^bsub>e\<^esub> = zint" "\"part = zint\"⌂");
  (*the term after =, as others = t at the term*)
  val msg = declared "" "\"int group\" =\n  zg (transparent)" "" "group.monoid e = zr";
  val _ =
    check msg (conflict "group.monoid e = zr" "group.monoid e = group.monoid zg" "\"others = zg\"⌂");
  val _ = \<^assert> (places_of msg = ["3", "2"]);
  (*others = t as the source of a view with a qualifier alone: the other view has a component of
    its own*)
  val msg =
    complaint thy
      "concept_instance e: \"int gview\"\n\
      \  where others = P (transparent)  gpart.inv = \"id\" (transparent)\n\
      \  rewrites \"gview.mpart (e P) = zr\"\n  if P: \"int gview\"";
  val _ =
    check msg
      (conflict "gview.mpart (e P) = zr" "mpart\<^bsub>e P\<^esub> = mpart\<^bsub>P\<^esub>" "\"others = P\"⌂");
  val _ = \<^assert> (places_of msg = ["3", "2"]);
  (*inside the block of a concept*)
  val msg =
    complaint thy
      "concept_instance (in group) sub9: group = \"\<S>\" (transparent)\n\
      \  rewrites \"group.monoid (group.sub9 \<S>) = under \<S>\"";
  val _ =
    check msg
      (conflict "group.monoid (group.sub9 \<S>) = under \<S>"
        "group.monoid (group.sub9 \<S>) = group.monoid \<S>" "\"others = \<S>\"⌂");
  val _ = \<^assert> (places_of msg = ["2", "1"]);
  (*the premises of the equation of the type layer are not closed here: a conflict all the same*)
  val _ =
    check (on_param "group.monoid (e L) = under L")
      (conflict "group.monoid (e L) = under L" "group.monoid (e L) = group.monoid L"
        "\"monoid = group.monoid K\"⌂");
  (*a concept fact inside a conjunction is reported first: the warning, then the conflict; in
    strict mode the error on the conjunction*)
  val conjoined = "comm_group K \<and> 0 < (n::int) \<Longrightarrow> group.monoid e = zr";
  val (msg, warnings) = capturing "The rewriting" on_zint conjoined;
  val _ = check msg (conflict conjoined "group.monoid e = zint" "\"monoid = zint\"⌂");
  val _ =
    check (cat_lines warnings)
      ("The rewriting \"" ^ conjoined ^ "\"⌂ should not have the concept fact \"comm_group K\" " ^
        "inside a conjunction. Please write it as a premise of its own");
  val _ =
    check (declared "declare [[concept_strict_mode]]\n" "\"int group\"" zint_clauses conjoined)
      ("The rewriting \"" ^ conjoined ^ "\"⌂ cannot have the concept fact \"comm_group K\" " ^
        "inside a conjunction. Please write it as a premise of its own");

  (*a conflict with another instance: at its declaration; where its source is the member that
    it continues, that member*)
  val msg = on_ints "group.monoid zh2 = zr";
  val _ = check msg (conflict "group.monoid zh2 = zr" "group.monoid zh2 = zint" "the instance \"zh2\"⌂");
  val _ = \<^assert> (places_of msg = ["2"] @ defined_at thy \<^const_name>\<open>zh2\<close>);
  val _ =
    check (on_ints "group.monoid z.group = zr")
      (conflict "group.monoid z.group = zr" "group.monoid z.group = z.monoid"
        "the instance \"z.monoid\"⌂");
  (*the same for the instance being declared, which continues a member*)
  val msg =
    complaint thy
      "concept_family fw\n\
      \concept_instance fw: monoid where carrier = \"UNIV :: int set\" (transparent)  mult = \"(+)\" (transparent)  one = \"0\" (transparent)\n\
      \  by (auto simp: algebra_simps)\n\
      \concept_instance fw: group where inv = \"uminus\" (transparent)\n\
      \  rewrites \"group.monoid fw.group = zr\"";
  val _ =
    check msg
      (conflict "group.monoid fw.group = zr" "group.monoid fw.group = fw.monoid"
        "the instance \"fw.monoid\"⌂");
  val _ = \<^assert> (places_of msg = ["5", "2"]);

  (*a member that defines no constant: its structure term is the member that it continues,
    whose sources are no clauses of this declaration*)
  val _ =
    check
      (complaint thy "concept_instance t: comm_group\n  rewrites \"group.monoid t.group = zr\"")
      (conflict "group.monoid t.group = zr" "group.monoid t.group = t.monoid"
        "the instance \"t.monoid\"⌂");
  val msg = complaint thy "concept_instance v: comm_group\n  rewrites \"group.monoid v.group = zr\"";
  val _ =
    check msg
      (conflict "group.monoid v.group = zr" "group.monoid v.group = zint"
        "the instance \"v.group\"⌂");
  val _ = \<^assert> (places_of msg = ["2"] @ defined_at thy \<^const_name>\<open>v.group\<close>);

  (*a conflict with a concept, at its declaration: a projection equation; the source that a
    projection equation makes of the clause gpart = zg; a component that the header maps, here
    on a parameter*)
  val msg = on_ints "group.monoid (gview.gpart P) = zr";
  val _ =
    check msg
      (conflict "group.monoid (gview.gpart P) = zr"
        "group.monoid gpart\<^bsub>P\<^esub> = mpart\<^bsub>P\<^esub>" "the concept \"gview\"⌂");
  val _ = \<^assert> (places_of msg = ["2"] @ defined_at thy \<^const_name>\<open>gview\<close>);
  val _ =
    check (declared "" "gview" " where gpart = zg (transparent)" "gview.mpart e = zr")
      (conflict "gview.mpart e = zr" "mpart\<^bsub>e\<^esub> = group.monoid zg" "the concept \"gview\"⌂");
  (*at the upper name of a view, the projection equation is the step at the head: it comes from
    the concept, and the existing rewriting is the lower name as read.  A clause that ends on the
    major chain, gpart.monoid, gives no source there; hp.part does.  Under a condition the lower
    name stays, the premise of its source not closed, so the restatement at the upper name is
    refused and the same at the lower name is kept*)
  val msg =
    declared "" "gview"
      " where gpart.monoid = zint (transparent)  gpart.inv = \"uminus\" (transparent)"
      "group.monoid (gview.gpart e) = zr";
  val _ =
    check msg
      (conflict "group.monoid (gview.gpart e) = zr"
        "group.monoid gpart\<^bsub>e\<^esub> = mpart\<^bsub>e\<^esub>" "the concept \"gview\"⌂");
  val _ = \<^assert> (places_of msg = ["2"] @ defined_at thy \<^const_name>\<open>gview\<close>);
  val msg =
    declared "" "hview" " where hp.part = zint (transparent)" "holder.part (hview.hp e) = zr";
  val _ =
    check msg
      (conflict "holder.part (hview.hp e) = zr" "part\<^bsub>hp\<^bsub>e\<^esub>\<^esub> = zint"
        "the concept \"hview\"⌂");
  val _ = \<^assert> (places_of msg = ["2"] @ defined_at thy \<^const_name>\<open>hview\<close>);
  fun on_view_param concept clauses eq =
    complaint thy ("concept_instance e: \"'a " ^ concept ^ "\" where " ^ clauses ^ "\n\
      \  rewrites \"" ^ eq ^ "\"\n  if K: \"'a group\"");
  val gview_param =
    "gpart.monoid = \"group.monoid K\" (transparent)  gpart.inv = \"group.inv K\" (transparent)";
  val _ =
    check (on_view_param "gview" gview_param "group.monoid (gview.gpart (e L)) = group.monoid L")
      (conflict "group.monoid (gview.gpart (e L)) = group.monoid L"
        "group.monoid gpart\<^bsub>e L\<^esub> = mpart\<^bsub>e L\<^esub>"
        "the concept \"gview\"⌂");
  val _ =
    check (warned (on_view_param "gview" gview_param) "gview.mpart (e L) = group.monoid L") "";
  val hview_param = "hp.part = \"group.monoid K\" (transparent)";
  val _ =
    check (on_view_param "hview" hview_param "holder.part (hview.hp (e L)) = group.monoid L")
      (conflict "holder.part (hview.hp (e L)) = group.monoid L"
        "part\<^bsub>hp\<^bsub>e L\<^esub>\<^esub> = mp\<^bsub>e L\<^esub>" "the concept \"hview\"⌂");
  val _ =
    check (warned (on_view_param "hview" hview_param) "hview.mp (e L) = group.monoid L") "";
  val msg =
    complaint thy
      ("concept_instance e: \"int group\"" ^ group_fields ^ "\n\
       \  rewrites \"monoid.carrier (holder.part H) = {}\"\n  for H :: \"int holder\"");
  val _ =
    check msg
      (conflict "monoid.carrier (holder.part H) = {}"
        "carrier\<^bsub>part\<^bsub>H\<^esub>\<^esub> = carrier\<^bsub>H\<^esub>" "the concept \"holder\"⌂");
  val _ = \<^assert> (places_of msg = ["2"] @ defined_at thy \<^const_name>\<open>holder\<close>);

  (*a conflict with the value of a component: the clause that gives it, also for a function
    applied to its arguments, whose value may begin with a pattern, and on an instance with a
    condition, where the value has no premise*)
  val msg = on_leaves "monoid.carrier e = {x. True}";
  val _ =
    check msg
      (conflict "monoid.carrier e = {x. True}" "carrier\<^bsub>e\<^esub> = UNIV" "\"carrier = UNIV\"⌂");
  val _ = \<^assert> (places_of msg = ["2", "1"]);
  val _ =
    check (on_leaves "monoid.mult e x y = x - y")
      (conflict "monoid.mult e x y = x - y" "mult\<^bsub>e\<^esub> x y = x + y" "\"mult = (+)\"⌂");
  val msg =
    declared "" "\"(int \<times> int) monoid\""
      "\n  where carrier = \"UNIV\" (transparent)\n    mult = \"\<lambda>(a, b) (c, d). (a + c, b + d)\" (transparent)\n    one = \"(0, 0)\" (transparent)"
      "monoid.mult e (a, b) (c, d) = (a - c, b - d)";
  val _ =
    check msg
      (conflict "monoid.mult e (a, b) (c, d) = (a - c, b - d)"
        "mult\<^bsub>e\<^esub> (a, b) (c, d) = (a + c, b + d)"
        "\"mult = \<lambda>(a, b) (c, d). (a + c, b + d)\"⌂");
  val _ = \<^assert> (places_of msg = ["5", "3"]);
  val _ =
    check
      (complaint thy
        "concept_instance e: monoid where carrier = \"{0..n}\" (transparent)  mult = \"max\" (transparent)  one = \"0\" (transparent)\n\
        \  rewrites \"monoid.one (e n) = 1\"\n  if nonneg: \"0 \<le> n\"  for n :: int")
      (conflict "monoid.one (e n) = 1" "one\<^bsub>e n\<^esub> = 0" "\"one = 0\"⌂");
  (*the clause whose path has a qualifier and others = t give the value*)
  val _ =
    check
      (declared "" "holder"
        " where carrier = \"UNIV :: int set\" (transparent)  part.mult = \"(+)\" (transparent)  part.one = \"0\" (transparent)"
        "monoid.one (holder.part e) = 1")
      (conflict "monoid.one (holder.part e) = 1" "one\<^bsub>part\<^bsub>e\<^esub>\<^esub> = 0"
        "\"part.one = 0\"⌂");
  val _ =
    check (declared "" "\"int group\" = zg (transparent)" "" "group.inv e = id")
      (conflict "group.inv e = id" "inv\<^bsub>e\<^esub> = uminus" "\"others = zg\"⌂");
  (*a component of another instance: that instance*)
  val msg = on_ints "monoid.carrier zint = {x. True}";
  val _ =
    check msg
      (conflict "monoid.carrier zint = {x. True}" "carrier\<^bsub>zint\<^esub> = UNIV"
        "the instance \"zint\"⌂");
  val _ = \<^assert> (places_of msg = ["2"] @ defined_at thy \<^const_name>\<open>zint\<close>);
  (*a component of a view with a qualifier that the header does not map: the instance, not the
    concept*)
  val msg =
    complaint thy
      ("concept_instance h: holder\n\
       \  where carrier = \"UNIV :: int set\" (transparent)  part.mult = \"(+)\" (transparent)  part.one = \"0\" (transparent)\n\
       \  by (auto simp: algebra_simps)\n" ^
        declaration "" "\"int group\"" group_fields "monoid.one (holder.part h) = 1");
  val _ =
    check msg
      (conflict "monoid.one (holder.part h) = 1" "one\<^bsub>part\<^bsub>h\<^esub>\<^esub> = 0"
        "the instance \"h\"⌂");
  val _ = \<^assert> (places_of msg = ["5", "1"]);
  (*a component that a member of a refinement takes over: the member that it continues*)
  val msg = on_ints "group.inv (s.comm_group G H) = uminus";
  val _ =
    check msg
      (conflict "group.inv (s.comm_group G H) = uminus"
        "inv\<^bsub>s.comm_group G H\<^esub> = inv\<^bsub>G\<^esub>" "the instance \"s.group\"⌂");
  val _ = \<^assert> (places_of msg = ["2"] @ defined_at thy \<^const_name>\<open>s.group\<close>);

  (*kept: a view without a source, under premises or not; a view of the instance's constant on
    other arguments, where the premises of the equation of its source are not closed and the
    term is the same; a left side that another equation of rewrites rewrites; a view of the
    instance that the source does not reach; the instance itself; parts of other terms*)
  val _ = check (warned on_ints "group.monoid e = zint") "";
  (*the obligation on the equation, after the axioms of a group but the three on UNIV*)
  val _ = check (leaves 5 "group.monoid e = zint") "no error";
  val _ = check (warned on_ints "0 < (n::int) \<Longrightarrow> group.monoid e = zint") "";
  val _ = check (warned on_ints "c \<Longrightarrow> group.monoid e = zint") "";
  val _ = check (warned on_param "group.monoid (e L) = group.monoid L") "";
  val _ = check (warned on_ints "dbl zr x = 3 * x") "";
  val _ = check (warned on_marked "marked.group e = zg") "";
  val _ = check (warned on_ints "e = zg") "";
  val _ = check (warned on_ints "under e = group.monoid e") "";
  val _ = check (warned on_ints "group.monoid zg = zint") "";

  (*not an equation under premises: refused, before the other checks*)
  fun not_equation eq =
    check (on_ints eq)
      ("The rewriting \"" ^ eq ^ "\"⌂ must have the form \"left = right\" or " ^
        "\"premises \<Longrightarrow> left = right\"");
  val _ = not_equation "\<And>n::int. group.monoid e = zint";
  val _ = not_equation "\<forall>n::int. dbl (group.monoid e) n = n + n";
  val _ = not_equation "group.monoid e = zint \<and> True";
  val _ = not_equation "group.monoid e \<equiv> zint";
  val _ = not_equation "0 < (n::int) \<Longrightarrow> group.monoid e = zint \<and> True";
\<close>

section \<open>A rewriting whose left side is a part of a variable\<close>

text \<open>An equation of rewrites whose left side is, under views of major parents, a variable (a
  parameter, the structure of a block, a variable of the equation) or a term with a variable at
  its head would rewrite that part of every structure of its type: refused in both modes, with
  the approved text (CONCEPT_DESIGN_C_INSTANCE.md 8.2), on the left side as it is stored, the
  arguments of its head rewritten.  Also where an attribute makes the equation so: then after
  the proof, citing the equation as it is stored, at the equation.  What the attributes make no
  equation is refused there too.\<close>

definition vbase :: "'a group \<Rightarrow> 'a monoid" where "vbase G = group.monoid G"

lemma in_singleton: "x = y \<Longrightarrow> x \<in> {y}" by simp

concept_instance vm: "'a marked"
  where group = "G" (transparent)  mark = "monoid.one (group.monoid G)" (transparent)
  if G: "'a group"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val simp_lemma = "\nPlease state it as a simp lemma instead";
  fun every_variable eq x T =
    "The rewriting \"" ^ eq ^ "\"⌂ cannot have the monoid part of the variable \"" ^ x ^
      "\" as its left side, since it would rewrite that of every \"" ^ T ^ "\"" ^ simp_lemma;

  (*a parameter; a variable of the equation, in both modes*)
  val _ = check (on_param "group.monoid K = under K") (every_variable "group.monoid K = under K" "K" "'a group");
  val _ = check (on_ints "group.monoid G = zint") (every_variable "group.monoid G = zint" "G" "int group");
  val _ =
    check (declared "declare [[concept_strict_mode]]\n" "\"int group\"" group_fields "group.monoid G = zint")
      (every_variable "group.monoid G = zint" "G" "int group");
  (*a term with a variable at its head*)
  val _ = check (on_ints "group.monoid (F (0::int)) = zint")
    ("The rewriting \"group.monoid (F (0::int)) = zint\"⌂ cannot have the monoid part of \"F 0\" as its left side, as \"F\" is a variable" ^
      simp_lemma);
  (*the structure of a block*)
  val _ =
    check (complaint thy ("concept_instance (in group) sub10: group = \"\<S>\" (transparent)\n\
      \  rewrites \"group.monoid \<S> = under \<S>\""))
    (every_variable "group.monoid \<S> = under \<S>" "\<S>" "'a group");
  (*a parameter under a part that its source gives, where its condition holds: as stored (on
    this theory, which has vm)*)
  val _ =
    check (complaint thy ("concept_instance e: \"'a group\" where monoid = \"group.monoid K\" (transparent)  inv = \"group.inv K\" (transparent)\n\
      \  rewrites \"group.monoid (marked.group (vm K)) = under K\"\n  if K: \"'a group\""))
    (every_variable "group.monoid (marked.group (vm K)) = under K" "K" "'a group");
  (*made so by attributes: after the proof, at the equation (line 2), as a meta equality too;
    printed as stored, so with vbase, whose name no constant of HOL has (HOL has an under)*)
  fun turned atts =
    complaint thy ("concept_instance e: \"int group\"" ^ group_fields ^
      "\n  rewrites " ^ atts ^ ": \"vbase (G :: int group) = group.monoid G\"\n\
      \  by (auto simp: algebra_simps vbase_def)");
  val msg = turned "[symmetric]";
  val _ = check msg (every_variable "group.monoid G = vbase G" "G" "int group");
  val _ = \<^assert> (#2 (marks msg) = ["2"]);
  val _ =
    check (turned "[symmetric, THEN eq_reflection]")
      (every_variable "group.monoid G \<equiv> vbase G" "G" "int group");
  (*a meta equality whose left side is such a part only as stored: the selector Simpset takes
    marked.group (vm K) to K, where the condition holds*)
  val msg =
    complaint thy ("concept_instance e: \"'a group\" where monoid = \"group.monoid K\" (transparent)  inv = \"group.inv K\" (transparent)\n\
      \  rewrites [symmetric, THEN eq_reflection]: \"vbase K = group.monoid (marked.group (vm K))\"\n\
      \  if K: \"'a group\"\n\
      \  using K by (auto simp: vbase_def group.inv_closed group.l_inv)");
  val _ = check msg (every_variable "group.monoid K \<equiv> vbase K" "K" "'a group");
  val _ = \<^assert> (#2 (marks msg) = ["2"]);
  (*no equation after the attribute, or the attributes: the equation as written, and what is
    left of it*)
  val msg = turned "[THEN in_singleton]";
  val _ =
    check msg
      ("The attribute of the rewriting \"vbase (G :: int group) = group.monoid G\"⌂ turns it into " ^
        "\"vbase G \<in> {group.monoid G}\", which is not an equation\nPlease remove it");
  val _ = \<^assert> (places_of msg = ["2"]);
  val _ =
    check (turned "[symmetric, THEN in_singleton]")
      ("The attributes of the rewriting \"vbase (G :: int group) = group.monoid G\"⌂ turn it into " ^
        "\"group.monoid G \<in> {vbase G}\", which is not an equation\n\
        \Please remove the attribute that does so");
  (*the second of two equations, also where an attribute before declares it: that equation*)
  val msg =
    complaint thy ("concept_instance e: \"int group\"" ^ group_fields ^
      "\n  rewrites \"vbase e = group.monoid e\"\n\
      \    and [simp, THEN in_singleton]: \"vbase (G :: int group) = group.monoid G\"\n\
      \  by (auto simp: algebra_simps vbase_def)");
  val _ = \<^assert> (String.isPrefix "The attributes of the rewriting \"vbase (G :: int group)" msg);
  val _ = \<^assert> (places_of msg = ["3"]);
\<close>

end
