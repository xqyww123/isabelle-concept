(*the context of an instance opened again in a later theory; with zone D's notation, the short
  names in the declaration of a nested instance, the refusal of a name that a refinement's type
  already has, and the hook Link_Reading*)
theory Core_Test_Context2
  imports Core_Test_Context
begin

text \<open>The short names of the facts stored in the context of an instance in an earlier theory
  are found when it is opened again, and so is that of a fact that its declaration stored in
  an earlier theory (Core_Test).\<close>

context group.sub begin
ML \<open>
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm host}, @{thm group.sub.host}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm whole}, @{thm group.sub.whole}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm closed}, @{thm group.sub.closed}));
\<close>
lemma host3: "group \<S>" by concept_fact
end

lemma "concept (group.sub G H) \<Longrightarrow> group G" by (rule group.sub.host3)

text \<open>The fact of an instance in a concept declared in the theory before, by its short name in
  a block of the concept: the prefix of that theory is in the lookup chain of the block.\<close>

context tagged begin
ML \<open>\<^assert> (Thm.eq_thm_prop (Proof_Context.get_thm \<^context> "tinst", @{thm tagged.tinst}))\<close>
end

section \<open>Short names, with zone D's notation\<close>

text \<open>In the block of a concept, the declaration of a nested instance reads the short names of
  the fields and of the instances of its ambient structure, with the views that the type asks
  for (CONCEPT_DESIGN_C_INSTANCE.md 3.1, 3.2, 4); a structure term where a proposition stands
  reads as its concept (12).  sub_s is group.sub written with short names: its conditions are
  those of group.sub.\<close>

concept_instance (in group) sub_s: group
  where carrier = "H" (transparent)  mult = "mult" (transparent)  one = "one" (transparent)  inv = "inv" (transparent)
  if closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> mult x y \<in> H"
    and one_in: "one \<in> H"
    and inv_in: "\<And>x. x \<in> H \<Longrightarrow> inv x \<in> H"
    and subset: "H \<subseteq> carrier"
  for H :: "'a set"
  apply (tactic \<open>left (7, 0) \<^context>\<close>)
  by (simp_all add: closed one_in inv_in subsetD[OF subset]
    monoid.assoc[OF group.monoid[OF group_axiom]] group.monoid[OF group_axiom]
    group.l_inv[OF group_axiom])

lemma "concept (group.sub_s G H) \<Longrightarrow> x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult (group.monoid G) x y \<in> H"
  by (rule group.sub_s.closed)
lemma "concept (group.sub_s G H) \<Longrightarrow> monoid.one (group.monoid G) \<in> H" by (rule group.sub_s.one_in)
lemma "concept (group.sub_s G H) \<Longrightarrow> x \<in> H \<Longrightarrow> group.inv G x \<in> H" by (rule group.sub_s.inv_in)
lemma "concept (group.sub_s G H) \<Longrightarrow> H \<subseteq> monoid.carrier (group.monoid G)"
  by (rule group.sub_s.subset)

text \<open>sub H, the instance of the ambient structure by its short name, as the term of = t and as
  a condition: in the block of marked it reads with the view of the major parent inserted, and
  as a proposition it reads as group of it.\<close>

concept_instance (in marked) msub: group = "sub H" (transparent)
  if subgroup: "sub H"
  for H
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

lemma "concept (marked.msub M H) \<Longrightarrow> group (group.sub (marked.group M) H)"
  by (rule marked.msub.subgroup)

text \<open>A name that the type of the instance already has is refused by the command, before any
  proof: a refinement takes no name of its type (7.2).  The command alone is run.\<close>

ML \<open>
  val _ = check (complaint \<^theory> "concept_instance (in comm_group) sub: group = \"\<S>\"")
    "The name \"sub\" is already bound to \"group.sub\" in concept \"group\"\n\
    \Concept \"comm_group\" inherits this name and cannot define it again\n\
    \Please use a different name";
\<close>

text \<open>A link decides the type that the reading of a condition needs (4): with marks on G and K,
  dmul x y has two candidates, the dmul of G and that of K, which nothing but the member that is
  continued tells apart, by H :: 'a set.  Every reading with links but the last one reads in
  zone D's context, where a reading that types leave open reads; without it the reading on which
  the link of the member is built already stops at dmul, and the command fails.\<close>

concept 'a dmonoid = carrier :: "'a set" + dmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a dgroup = "'a dmonoid" + inv :: "'a \<Rightarrow> 'a"

concept_family ds

concept_instance ds: dmonoid
  where carrier = "H" (transparent)  dmul = "dmonoid.dmul G" (transparent)  one = "dmonoid.one G" (transparent)
  if G: "'a dmonoid" and K: "'b dmonoid"
  for H :: "'a set"
  done

ML \<open>
  val thy = \<^theory>;
  val text =
    "concept_instance ds: dgroup\n  where inv = \"dgroup.inv G\"\n" ^
    "  if G: \"'a dgroup\" (structure) and K: \"'b dgroup\" (structure)\n" ^
    "    and closed: \"\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> dmul x y \<in> H\"\n  for H";
  val _ = check (complaint thy text) "no error";
  (*without zone D's context for the readings with links*)
  val without = Context.theory_map (Concept_Instance.Link_Reading.remove (0, "Concept.Concept")) thy;
  val _ = \<^assert> (String.isPrefix "Ambiguous name \"dmul\"" (complaint without text));
\<close>

end
