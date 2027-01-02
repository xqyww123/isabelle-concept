(*tests of the context of an instance (instance-context plan, section 1)*)
theory Core_Test_Context
  imports Core_Test3
begin

section \<open>An instance in a concept\<close>

text \<open>The host and the parameters are fixed; concept of the instance term is assumed; the
  fact by the name sub_axiom is taken apart, so concept_fact has the host.  A lemma is stored
  under the name of the instance, with the one premise concept of the instance term.\<close>

context group.sub begin
lemma host: "group \<S>" by concept_fact
lemma whole: "group (group.sub \<S> H)" by (rule sub_axiom)
ML \<open>
  val _ =
    \<^assert> (Concept_Package.place_of \<^context> =
      Concept_Package.In_Instance \<^const_name>\<open>group.sub\<close>);
\<close>
end

lemma "concept (group.sub G H) \<Longrightarrow> group G" by (rule group.sub.host)
lemma "concept (group.sub G H) \<Longrightarrow> group (group.sub G H)" by (rule group.sub.whole)

ML \<open>
  val _ = \<^assert> (Thm.nprems_of @{thm group.sub.host} = 1);
  val _ = \<^assert> (null (Thm.hyps_of @{thm group.sub.host}));
\<close>

text \<open>The same with the target written in the command.  A short name of a fact that a block
  of the instance stored is its global form, with the premise concept of the instance on
  schematic parameters, as a short name in the block of a concept is (instance-context plan,
  section 1, "名字").\<close>

lemma (in group.sub) host2: "group \<S>" by concept_fact

context group.sub begin
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm host}, @{thm group.sub.host}))\<close>
end

lemma "concept (group.sub G H) \<Longrightarrow> group G" by (rule group.sub.host2)


section \<open>Instances without a condition, with one, and members\<close>

text \<open>A global instance without a condition assumes nothing: a lemma has no premise.\<close>

context zg begin
lemma zg_fact: "group zg" by (rule zg_axiom)
end

ML \<open>val _ = \<^assert> (Thm.nprems_of @{thm zg.zg_fact} = 0)\<close>

text \<open>A global instance with a condition assumes concept of the instance term.\<close>

context capped begin
lemma cap: "monoid (capped n)" by (rule capped_axiom)
end

lemma "concept (capped m) \<Longrightarrow> monoid (capped m)" by (rule capped.cap)
ML \<open>val _ = \<^assert> (Thm.nprems_of @{thm capped.cap} = 1)\<close>

text \<open>A global instance with parameters and without a condition assumes nothing: its
  parameters are fixed, and a lemma has no premise.\<close>

context shifted begin
ML \<open>val _ = \<^assert> (is_some (Variable.lookup_fixed \<^context> "k"))\<close>
lemma sh: "monoid (shifted k)" by (rule shifted_axiom)
end

ML \<open>val _ = \<^assert> (Thm.nprems_of @{thm shifted.sh} = 0)\<close>
lemma "monoid (shifted j)" by (rule shifted.sh)

text \<open>A member of a family that defines a constant, without a condition: its fact is bound by
  the last segment of its name, it assumes nothing, and a lemma is stored under its name
  without a premise.\<close>

context z.group begin
lemma zg_only: "group z.group" by (rule group_axiom)
end

ML \<open>val _ = \<^assert> (Thm.nprems_of @{thm z.group.zg_only} = 0)\<close>

text \<open>A member that defines no constant, on a member without a condition and on one with a
  condition.  On the member with a condition the context assumes concept of its term, so a
  lemma has that premise.\<close>

context z.comm_group begin
lemma zc: "comm_group z.group" by (rule comm_group_axiom)
end

ML \<open>val _ = \<^assert> (Thm.nprems_of @{thm z.comm_group.zc} = 0)\<close>

context c.comm_monoid begin
lemma cc: "comm_monoid (c.monoid n)" by (rule comm_monoid_axiom)
end

lemma "concept (c.monoid m) \<Longrightarrow> comm_monoid (c.monoid m)" by (rule c.comm_monoid.cc)
ML \<open>val _ = \<^assert> (Thm.nprems_of @{thm c.comm_monoid.cc} = 1)\<close>

text \<open>An instance without parameters whose type has a type variable with a sort: the type
  variable is fixed in its context with its sort, so a statement there can name it.\<close>

concept_instance zz: "'a::zero pointed"
  where carrier = "{0}" (transparent)  mult = "\<lambda>x y. 0" (transparent)  one = "0" (transparent)  pt = "0" (transparent)
  by auto

context zz begin
lemma zero_pt: "pointed.pt (zz :: 'a pointed) = 0" by simp
lemma whole_zz: "pointed (zz :: 'a pointed)" by (rule zz_axiom)
end

text \<open>The fact of the instance in its context is taken apart by assumption destruction, whose
  concept facts without premises are safe introduction rules there.\<close>

context group.sub begin
lemma "group (group.sub \<S> H)" by safe
end

text \<open>The declaration of zg has made its fact such a rule in the theory: the context of zg, which
  takes it apart again, opens without a warning.\<close>

ML \<open>
  val (_, said) = Thread_Messages.warnings (fn () => state_after \<^theory> "context zg begin");
  val _ = \<^assert> (null said);
\<close>


section \<open>The lookup chain\<close>

text \<open>In a theory after the one that declares an instance, a short name in its context means
  first a fact that the declaration stored under the name of the instance, then one of the
  chain of its host: closed is the destruction lemma group.sub.closed, not the axiom
  monoid.closed; inv_closed is that of group, assoc that of monoid.\<close>

context group.sub begin
ML \<open>
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm closed}, @{thm group.sub.closed}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm of_concept}, @{thm group.sub.of_concept}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm inv_closed}, @{thm group.inv_closed}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm assoc}, @{thm monoid.assoc}));
\<close>
end

text \<open>In the context of a member that defines no constant, the members with the same constant
  at the head of their structure terms whose concepts are its ancestors are on the chain: nonneg
  is the destruction lemma of c.monoid; top, the equation of rewrites of c.comm_monoid, is its
  own.\<close>

context c.comm_monoid begin
ML \<open>
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm nonneg}, @{thm c.monoid.nonneg}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm top}, @{thm c.comm_monoid.top}));
\<close>
end

text \<open>A member whose concept is not an ancestor is not on the chain: in the context of z.group
  the lemma zc of z.comm_group has no short name, while in the context of z.comm_group the
  lemma zg_only of z.group has one.  Nor is a member whose concept is an ancestor but with
  another constant at the head of its structure term: in the context of z.comm_group the
  lemma zm_only of z.monoid has no short name.\<close>

context z.monoid begin
lemma zm_only: "monoid z.monoid" by (rule monoid_axiom)
end

context z.group begin
ML \<open>val _ = \<^assert> (not (can (Proof_Context.get_thms \<^context>) "zc"))\<close>
end

context z.comm_group begin
ML \<open>
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm zg_only}, @{thm z.group.zg_only}));
  val _ = \<^assert> (not (can (Proof_Context.get_thms \<^context>) "zm_only"));
\<close>
end

text \<open>A member that defines no constant is on the chain of another that continues the same
  member, the nearer ancestor first, after the context's own name: in the context of z.acg,
  zc is that of z.comm_group, and both, a name of z.group and of z.comm_group, is that of
  z.comm_group until z.acg has its own.\<close>

context z.group begin
lemma both: "group z.group" by (rule group_axiom)
end

context z.comm_group begin
lemma both: "comm_group z.group" by (rule comm_group_axiom)
end

context z.acg begin
ML \<open>
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm zc}, @{thm z.comm_group.zc}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm both}, @{thm z.comm_group.both}));
\<close>
end

context z.acg begin
lemma both: "acg z.group" by (rule acg_axiom)
end

context z.acg begin
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm both}, @{thm z.acg.both}))\<close>
end

text \<open>The structure terms are not compared (the owner, 2026-12-05).  So members declared on
  different types count too: p.comm_monoid is declared on int and p.acm on any type, and in
  the context of p.acm the short name foo is the lemma of p.comm_monoid, which is about int.\<close>

concept 'a acm = "'a comm_monoid" + assumes acm_one: "one \<in> carrier"

concept_family p

concept_instance p: monoid
  where carrier = "{x}" (transparent)  mult = "\<lambda>_ _. x" (transparent)  one = "x" (transparent)
  for x :: 'a
  by auto

concept_instance p: comm_monoid
  for x :: int
  .

concept_instance p: acm
  for x :: 'a
  by simp

context p.comm_monoid begin
lemma foo: "monoid.one (p.monoid x) = x" by simp
end

context p.acm begin
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm foo}, @{thm p.comm_monoid.foo}))\<close>
end

text \<open>The members with the same constant at the head of their structure terms are on the
  chain whatever the names of their type variables: e.comm_monoid names its type variable 'b
  where e.monoid has 'a, and of_concept in its context is that of e.monoid.\<close>

concept_family e

concept_instance e: monoid
  where carrier = "{x}" (transparent)  mult = "\<lambda>_ _. x" (transparent)  one = "x" (transparent)
  for x :: 'a
  by auto

concept_instance e: comm_monoid
  for x :: 'b
  .

context e.comm_monoid begin
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm of_concept}, @{thm e.monoid.of_concept}))\<close>
end

text \<open>After those members, the context of a global instance has the lookup chain of the
  concept that it declares (the owner, 2026-11-12): inv_closed is that of group and assoc that
  of monoid in the context of zg, an instance in no family, and of z.group, a member with its
  own constant.  In the context of c.comm_monoid, a member that defines no constant, the chain
  is that of its own concept comm_monoid, not of monoid, the concept of c.monoid: mcomm is that
  of comm_monoid and assoc that of monoid, while nonneg is still that of c.monoid.\<close>

context zg begin
ML \<open>
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm inv_closed}, @{thm group.inv_closed}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm assoc}, @{thm monoid.assoc}));
\<close>
end

context z.group begin
ML \<open>
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm inv_closed}, @{thm group.inv_closed}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm assoc}, @{thm monoid.assoc}));
\<close>
end

context c.comm_monoid begin
ML \<open>
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm mcomm}, @{thm comm_monoid.mcomm}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm assoc}, @{thm monoid.assoc}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm nonneg}, @{thm c.monoid.nonneg}));
\<close>
end

text \<open>The instance's own facts come first, then those of the members, then those of the
  concept: once z.group stores a lemma inv_closed, inv_closed is that lemma in the context of
  z.group and in that of z.comm_group, which continues z.group.\<close>

context z.comm_group begin
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm inv_closed}, @{thm group.inv_closed}))\<close>
end

context z.group begin
lemma inv_closed: "group z.group" by (rule group_axiom)
end

context z.group begin
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm inv_closed}, @{thm z.group.inv_closed}))\<close>
end

context z.comm_group begin
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm inv_closed}, @{thm z.group.inv_closed}))\<close>
end


section \<open>The fixes of a member that defines no constant\<close>

text \<open>They are its own for variables, in the order of the parameters of the member that it
  continues, which is not that of their names here: a definition in its context takes them in
  that order.\<close>

concept_family d

concept_instance d: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  for b :: nat and a :: bool
  by (auto simp: algebra_simps)

concept_instance d: comm_monoid
  for b a
  by (auto simp: algebra_simps)

context d.comm_monoid begin
definition dpair where "dpair = (a, b)"
end

ML \<open>
  val _ =
    \<^assert> (Logic.unvarifyT_global (Sign.the_const_type \<^theory> \<^const_name>\<open>d.comm_monoid.dpair\<close>) =
      \<^typ>\<open>nat \<Rightarrow> bool \<Rightarrow> bool \<times> nat\<close>);
\<close>




section \<open>A definition in the context of an instance\<close>

text \<open>The constant is a constant of the theory under the name of the instance, with the
  parameters that its right side uses.\<close>

context group.sub begin
definition core where "core = H"
end

ML \<open>
  val _ =
    \<^assert> (Logic.unvarifyT_global (Sign.the_const_type \<^theory> \<^const_name>\<open>group.sub.core\<close>) =
      \<^typ>\<open>'a set \<Rightarrow> 'a set\<close>);
\<close>
lemma "group.sub.core H = H" by (rule group.sub.core_def)

text \<open>A constant defined in the context of an instance is reached only by the whole name of the
  instance: each segment of its path is a mandatory qualifier (zone D relies on this).\<close>

ML \<open>
  fun intern s = Proof_Context.intern_const \<^context> s;
  val _ = \<^assert> (intern "group.sub.core" = \<^const_name>\<open>group.sub.core\<close>);
  val _ = \<^assert> (forall (fn s => intern s <> \<^const_name>\<open>group.sub.core\<close>) ["core", "sub.core"]);
  val _ = \<^assert> (intern "d.comm_monoid.dpair" = \<^const_name>\<open>d.comm_monoid.dpair\<close>);
  val _ = \<^assert> (forall (fn s => intern s <> \<^const_name>\<open>d.comm_monoid.dpair\<close>)
    ["dpair", "comm_monoid.dpair"]);
\<close>


section \<open>The command concept_instance inside the context of an instance\<close>

ML \<open>
  val thy = \<^theory>;
  fun error_in opening s = complaint thy (opening ^ "\nconcept_instance " ^ s);
  val fields = " where carrier = \"UNIV :: int set\"  mult = \"(+)\"  one = \"0\"";
  val _ = check (error_in "context group.sub begin" ("e: monoid" ^ fields))
    "concept_instance⌂ cannot be used inside the context of the instance \"group.sub\"";
  val _ = check (error_in "context z.comm_group begin" ("e: monoid" ^ fields))
    "concept_instance⌂ cannot be used inside the context of the instance \"z.comm_group\"";

  (*the operations that a context of an instance does not have: the approved texts*)
  val _ =
    check
      (complaint thy
        "context group.sub begin\nglobal_interpretation semigroup \"(+) :: nat \<Rightarrow> nat \<Rightarrow> nat\"\n  by unfold_locales (rule add.assoc)")
      (cat_lines
        ["global_interpretation cannot be used in the context of the instance \"group.sub\"",
         "Please use interpretation instead, whose facts last until the end of this context, or write global_interpretation outside the context of the instance"]);
  val _ =
    check
      (complaint thy
        "context group.sub begin\nsublocale semigroup \"(+) :: nat \<Rightarrow> nat \<Rightarrow> nat\"\n  by unfold_locales (rule add.assoc)")
      (cat_lines
        ["sublocale cannot be used in the context of the instance \"group.sub\": an instance is not a locale",
         "Please use interpretation instead, whose facts last until the end of this context"]);
\<close>

text \<open>What Isabelle shows of the context of an instance: the approved head with the type of the
  instance by the concept that it declares, the fixes, and the assumption without a name, or no
  assumption.\<close>

context group.sub begin
ML \<open>
  val shown = Protocol_Message.clean_output (Pretty.string_of (Pretty.chunks (Local_Theory.pretty \<^context>)));
  val _ = \<^assert> (String.isPrefix "instance group.sub :: 'a group\n" shown);
  val _ = \<^assert> (String.isSubstring "fixes \<S> :: \"'a group\"\n  and H :: \"'a set\"" shown);
  val _ = \<^assert> (String.isSubstring "assumes \"concept (sub\<^bsub>\<S>\<^esub> H)" shown);
  val _ = \<^assert> (not (String.isSubstring "sub_axiom" shown));
\<close>
end

text \<open>Without parameters nothing is fixed, and no line of fixes is shown.  Without a condition
  nothing is assumed either (zg); nor where the condition makes the hidden field True
  (trivially, if c: "True"); a condition that does not assumes the concept of the instance
  (fin, if f: "finite UNIV").  The lines of the elements are not indented, as in the block of
  a concept.\<close>

ML \<open>
  fun shown_as expected ctxt =
    let
      val shown =
        Protocol_Message.clean_output (Pretty.string_of (Pretty.chunks (Local_Theory.pretty ctxt)));
    in if shown = expected then () else error ("Shown:\n" ^ shown) end;
\<close>

context zg begin
ML \<open>shown_as "instance zg :: int group" \<^context>\<close>
end

context trivially begin
ML \<open>shown_as "instance trivially :: int monoid" \<^context>\<close>
end

context fin begin
ML \<open>shown_as "instance fin :: 'a set monoid\nassumes \"concept fin\"" \<^context>\<close>
end

text \<open>The type of the structure term, not of the constant (shifted, capped); a refinement by
  its own name, also for a member that defines no constant (z.comm_group on z.group).\<close>

context shifted begin
ML \<open>shown_as "instance shifted :: int monoid\nfixes k :: \"nat\"" \<^context>\<close>
end

context capped begin
ML \<open>shown_as "instance capped :: int monoid\nfixes n :: \"int\"\nassumes \"concept (capped n)\"" \<^context>\<close>
end

context z.comm_group begin
ML \<open>shown_as "instance z.comm_group :: int comm_group" \<^context>\<close>
end

text \<open>An instance in a concept, declared in a theory that has no lemma of a block of that
  concept: its fact is found by its short name in a block of the concept in a later theory
  (Core_Test_Context2).\<close>

concept_instance (in tagged) tinst: monoid = "tagged.monoid \<S>" (transparent)
  done

section \<open>of_concept without a proposition in the context of an instance\<close>

text \<open>Without an argument it means the same as with _ (the owner, 2026-12-02).  In the context of
  an instance in a concept: on a destruction lemma, the lemma with its premise concept t
  discharged by the assumption of the context; on a rule of the concept, which wants group t, a
  rule without a concept premise, under that assumption (instance-context plan, section 1).\<close>

context group.sub begin
ML \<open>
  val thy = \<^theory>;
  fun is_concept th =
    (case try HOLogic.dest_Trueprop (Thm.prop_of th) of
      SOME (Const (c, _) $ _) => c = Concept_Type.base_name thy
    | _ => false);
  val assumed = the_single (filter is_concept (Assumption.all_prems_of \<^context>));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm closed[of_concept]}, @{thm closed[of_concept _]}));
  val _ =
    \<^assert> (Thm.eq_thm_prop (@{thm closed[of_concept _]}, @{thm group.sub.closed} OF [assumed]));
  val made = @{thm group.l_inv[of_concept _]};
  val _ = \<^assert> (Thm.eq_thm_prop (made, @{thm group.l_inv[of_concept]}));
  val _ = \<^assert> (not (exists (Concept_Reasoner.is_concept_premise thy) (Thm.prems_of made)));
  val _ = \<^assert> (Thm.hyps_of made = [Thm.prop_of assumed]);
  (*on the term of the instance, not on that of the host, which is a group too*)
  val _ =
    \<^assert>
      (Thm.eq_thm_prop (made, @{thm group.l_inv[of_concept "group (group.sub \<S> H)"]}));
\<close>
end

text \<open>At an instance without a condition, a site that holds copies, the short name means the copy
  that the instance has by a name, which the site holds, and of_concept _ gives it without its
  mark, so that a deletion through it reaches the declared copy.\<close>

lemma (in group) l_inv_s [simp]:
  "x \<in> monoid.carrier (group.monoid \<S>) \<Longrightarrow>
    monoid.mult (group.monoid \<S>) (group.inv \<S> x) x = monoid.one (group.monoid \<S>)"
  by (rule l_inv[of_concept _])

context zg begin
ML \<open>
  val thy = \<^theory>;
  val site =
    the (find_first (fn name => Long_Name.base_name name = "zg") (Concept_Import.site_names thy));
  val held = map #copy (Concept_Import.copies_at thy site);
  val th = @{thm group.l_inv_s[of_concept _]};
  val _ = \<^assert> (exists (fn copy => Thm.eq_thm_prop (copy, th)) held);
  val _ = \<^assert> (Thm.eq_thm_prop (th, @{thm group.l_inv_s[of_concept]}));
  val _ = \<^assert> (null (Thm.hyps_of th));
\<close>
end

text \<open>The import gains a rule after the copy is stored, so that a copy made now differs from
  the stored one: of_concept _ on the copy by the short name still gives that copy, the stored
  one.\<close>

definition tick :: "'a \<Rightarrow> 'a" where "tick x = x"

lemma (in group) l_inv_t [simp]:
  "x \<in> monoid.carrier (group.monoid \<S>) \<Longrightarrow>
    tick (monoid.mult (group.monoid \<S>) (group.inv \<S> x) x) = monoid.one (group.monoid \<S>)"
  unfolding tick_def by (rule l_inv[of_concept _])

declare tick_def [concept_import_simp]

context zg begin
ML \<open>
  val thy = \<^theory>;
  val site =
    the (find_first (fn name => Long_Name.base_name name = "zg") (Concept_Import.site_names thy));
  fun has_tick th = exists_Const (fn (c, _) => c = \<^const_name>\<open>tick\<close>) (Thm.prop_of th);
  val th = @{thm group.l_inv_t[of_concept _]};
  val _ =
    \<^assert>
      (exists (fn {copy, ...} => Thm.eq_thm_prop (copy, th)) (Concept_Import.copies_at thy site));
  val _ = \<^assert> (has_tick th);
\<close>
end

context group.sub begin
ML \<open>
  (*a copy made now: the import has taken tick away*)
  val _ = \<^assert> (not (has_tick @{thm group.l_inv_t[of_concept _]}));
\<close>
end

section \<open>The instance term and the concept of an instance\<close>

text \<open>Concept_Instance.instance_term_and_concept gives the instance term of the context and the
  concept of its rule, without the rule: for an instance in a concept, global instances without
  and with a condition, and a member of a family that defines no constant.\<close>

ML \<open>
  val thy = \<^theory>;
  val names = ["group.sub", "zg", "capped", "z.comm_group"];
  val xs = map (the o Concept_Instance.instance_named thy) names;
  val pairs = map (Concept_Instance.instance_term_and_concept thy) xs;
  val _ =
    \<^assert> (eq_list (op aconv)
      (map #1 pairs, map (#term o Concept_Instance.instance_elements thy) xs));
  val _ =
    \<^assert> (map #2 pairs =
      [\<^const_name>\<open>group\<close>, \<^const_name>\<open>group\<close>, \<^const_name>\<open>monoid\<close>,
       \<^const_name>\<open>comm_group\<close>]);
  val _ =
    \<^assert> (eq_list (op aconv)
      ([#1 (nth pairs 2), #1 (nth pairs 3)], [\<^term>\<open>capped n\<close>, \<^term>\<open>z.group\<close>]));
\<close>

end
