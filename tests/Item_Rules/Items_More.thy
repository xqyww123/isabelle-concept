(*Tests 9, 13 and 15 of CONCEPT_ITEM_RULES_PLAN.md 13: deleting the theorem of an item rule or
  of the rule of a view; the item rule after a merge of theories; an activation on a structure of
  another type.  Also the base fact that strengthening gives, which is no candidate (6 of the
  plan).  What each check checks goes to items_more*.out next to this theory*)
theory Items_More
  imports Items_Base
begin

ML \<open>
  val {note, check, finish} = IT.checker \<^theory> "items_more.out";
  val thy = \<^theory>;

  (*the attribute concept_intro del on th, in thy'*)
  fun delete th thy' =
    #2 (Thm.theory_attributes (map (Attrib.attribute_global thy') @{attributes [concept_intro del]}) th thy');
  fun item_entries thy' s =
    IT.R.entries_for (Proof_Context.init_global thy')
      (IT.R.form_prop (the (IT.R.form_of_goal (Proof_Context.init_global thy')
        (IT.prop (Proof_Context.init_global thy') s))))
    |> filter (fn {rule, concept, ...} =>
      Thm.nprems_of rule = 1 andalso concept = IT.full thy' "comm_group");

  (*9. a deletion of the theorem that states an item rule warns and deletes nothing; so does one of
    the rule of a view, whose source is given (14.4 of the plan)*)
  val (thy9, said9) = IT.warned (delete (IT.fake thy "twin S \<Longrightarrow> comm_group (twin.a S)")) thy;
  val _ = note ("9: deleting the item rule: " ^ commas said9);
  val _ = check "9: deleting an item rule warns Not a declared concept_intro rule"
    (exists (String.isPrefix "Not a declared concept_intro rule:") said9);
  val _ = check "9: the item rule stays" (length (item_entries thy9 "comm_group (twin.a X)") = 1);
  val (thy9', said9') = IT.warned (delete (IT.fake thy "twin S \<Longrightarrow> Items_Base.group (twin.a S)")) thy;
  val _ = note ("9: deleting the rule of the view: " ^ commas said9');
  val _ = check "9: deleting the rule of a view warns the same"
    (exists (String.isPrefix "Not a declared concept_intro rule:") said9');
  val _ = check "9: comm_group (twin.a X) still proved from twin X"
    (let
       val ctxt = Proof_Context.init_global thy9' |> Variable.declare_term (Free ("X", \<^typ>\<open>'a twin\<close>));
       val (th, ctxt') = Assumption.add_assumes [Thm.cterm_of ctxt (IT.prop ctxt "twin X")] ctxt |>> hd;
       val ctxt'' = IT.R.destruct_assms {safe_intro = true, notation = false, masked_entries = false}
         IT.R.In_Context [th] ctxt';
     in IT.proves ctxt'' "Items_Base.group (twin.a X)" end);

  (*13. a diamond of theories: the item rule of twin, made in the common ancestor, is one entry
    with one source after the merge, and every entry is what its sources put*)
  val ta = IT.child "Items_A" [thy] I;
  val tb = IT.child "Items_B" [thy] I;
  val tm = IT.child "Items_M" [ta, tb] I;
  val _ = check "13: one entry for the item rule on twin.a after the merge"
    (length (item_entries tm "comm_group (twin.a X)") = 1);
  val _ = check "13: its source is given, from no rule"
    (case IT.R.entry_sources tm (IT.R.canonical (Thm.prop_of (#rule (hd (item_entries tm "comm_group (twin.a X)"))))) of
      SOME {rules = [], given = true, ...} => true
    | _ => false);
  val _ = check "13: the sources agree" (IT.R.sources_agree tm);

  val _ = finish ();
\<close>

text \<open>The base fact that strengthening gives (6 of the plan: it is not given, and "the same as
  before item rules" excludes it).  The item of gxg, monoid (group.monoid (trg ?S)), has its own
  item rule, so it is not stored, and the base fact concept (trg G) that strengthening gave it is
  no candidate for a goal concept ?x; it stays provable by the search, through the base fact entry
  of the item rule.  A change of either shows here.\<close>

axiomatization trg :: "'a group \<Rightarrow> 'a group"
concept 'a gxg = "'a group" + assumes gs: "Items_Base.monoid (group.monoid (trg \<S>))"

lemma
  fixes G :: "'a group"
  assumes g: "gxg G"
  shows True
proof -
  ML_val \<open>
    val {note, check, finish} = IT.checker \<^theory> "items_more_base.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms g} \<^context>;
    val found = IT.instances ctxt1 "concept (?x :: 'a group)";
    val _ = note ("base fact: concept ?x: " ^ commas found);
    val _ = check "base fact: concept (trg G) is no candidate" (not (member (op =) found "concept (trg G)"));
    val _ = check "base fact: concept (trg G) is proved" (IT.proves ctxt1 "concept (trg G)");
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>15: an activation on a structure of another type instantiates the list by the type of the
  term (Concept_Type.app); the item is proved and is a candidate.  On twinr (pp.x P) with
  P :: nat pp: a view at the head, so the items go through the gate (passed over by it) on
  nat twinr.  The candidate is read both from the goal (IT.instances) and from context_facts.
  A betapply in place of app is caught by construction, at the registration of the first
  polymorphic concept with an item rule of its own; this case shows an activation on another type
  that goes through the gate.\<close>

concept 'a pp = x: "'a twinr"

lemma
  fixes P :: "nat pp"
  assumes t: "twinr (pp.x P)"
  shows True
proof -
  ML_val \<open>
    val {note, check, finish} = IT.checker \<^theory> "items_more_15.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms t} \<^context>;
    val _ = check "15: comm_group (twin.a (pp.x P)) on nat twinr is proved"
      (IT.proves ctxt1 "comm_group (twin.a (pp.x P))");
    val found = IT.instances ctxt1 "comm_group (?G :: nat group)";
    val _ = note ("15: comm_group ?G: " ^ commas found);
    val _ = check "15: twin.a (pp.x P) is a candidate" (member (op =) found "comm_group (twin.a (pp.x P))");
    val listed = IT.given ctxt1 "comm_group";
    val _ = note ("15: given: " ^ IT.show_list ctxt1 listed);
    val _ = check "15: twin.a (pp.x P) is given once" (IT.times ctxt1 listed "comm_group (twin.a (pp.x P))" = 1);
    val _ = check "15: each offered proposition is that of its theorem" (IT.honest listed);
    val _ = finish ();
  \<close>
  show True ..
qed

end
