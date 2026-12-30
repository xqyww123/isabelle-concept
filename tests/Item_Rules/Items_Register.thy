(*Tests 1, 2 and 6 of CONCEPT_ITEM_RULES_PLAN.md 13: which item rules a concept registers, with
  what source, position and safety, and which items have their own; a goal with a schematic
  variable gets the items that an item rule marks as candidates; and concept B2's test 1 (B2-1),
  a candidate that the activation forms and the goal would expand.  The lists of the concepts and
  what each check checks go to items_register.out and items_register_*.out next to this theory*)
theory Items_Register
  imports Items_Steps
begin

ML \<open>
  val {note, check, finish} = IT.checker \<^theory> "items_register.out";
  val thy = \<^theory>;
  val ctxt = \<^context>;
  fun item_list c =
    IT.items thy c |> map (fn (p, m) => p ^ (case m of SOME v => "  mark " ^ v | NONE => ""));
  val _ = List.app (fn c => (note ("list of " ^ c ^ ":"); List.app (note o prefix "  ") (item_list c)))
    ["twin", "dec", "graded", "tf", "twinr", "quad", "zfn"];

  (*1. registration: the item rules of twin are entries of the theory, given, without a rule as
    their source, at the position of the declaration of twin; safety by the declaration*)
  val twin = IT.full thy "twin";
  val pos_twin = Name_Space.the_entry_pos (Sign.const_space thy) twin;
  fun theory_entry s =
    IT.R.entries_for ctxt (IT.R.form_prop (the (IT.R.form_of_goal ctxt (IT.prop ctxt s))))
    |> filter (fn {rule, ...} => Thm.nprems_of rule = 1);
  val ta = theory_entry "comm_group (twin.a X)";
  val ta = filter (fn {concept, ...} => concept = IT.full thy "comm_group") ta;
  val _ = check "1: twin.a has one entry of comm_group with a premise, the item rule" (length ta = 1);
  val {rule, safety, pos, ...} = hd ta;
  val _ = note ("  the item rule: " ^ IT.show ctxt (Thm.prop_of rule));
  val _ = check "1: its proposition is twin ?S ==> comm_group (twin.a ?S)"
    (IT.show ctxt (Thm.prop_of rule) = "twin ?\<S> \<Longrightarrow> comm_group (twin.a ?\<S>)");
  val _ = check "1: safe by the system" (safety = IT.R.Safe_By_System);
  val _ = check "1: at the declaration of twin" (Position.line_of pos = Position.line_of pos_twin);
  val sources = IT.R.entry_sources thy (IT.R.canonical (Thm.prop_of rule));
  val _ = check "1: given, from no rule"
    (case sources of SOME {rules = [], given = true, ...} => true | _ => false);
  val gc = theory_entry "comm_group (graded.comp X j)";
  val _ = check "1: graded.comp has one item rule, unsafe"
    (case gc of [{safety = IT.R.Unsafe, ...}] => true | _ => false);

  (*2. which items have their own item rule*)
  fun mark_of c p = (case find_first (fn (q, _) => q = p) (IT.items thy c) of SOME (_, m) => m | NONE => NONE);
  val _ = check "2: a part" (mark_of "twin" "twin ?\<S> \<Longrightarrow> comm_group (twin.a ?\<S>)" = SOME "Items_Base.twin.a");
  val _ = check "2: a field with an index"
    (mark_of "graded" "graded ?\<S> \<Longrightarrow> comm_group (graded.comp ?\<S> ?i)" = SOME "Items_Base.graded.comp");
  val _ = check "2: a function on a part"
    (mark_of "tf" "tf ?\<S> \<Longrightarrow> Items_Base.group (f3 n0 (twin.a ?\<S>))" = SOME "Items_Base.twin.a.Items_Base.f3");
  val _ = check "2: a descendant's item is marked by twin's item rule, not its own"
    (is_some (mark_of "twinr" "twinr ?\<S> \<Longrightarrow> comm_group (twin.a ?\<S>)"));
  val _ = check "2: an item without ?S has no item rule"
    (is_none (mark_of "zfn" "zfn ?\<S> \<Longrightarrow> cring undefined"));

  val _ = note "-- the cases in proofs";
\<close>

text \<open>6: a goal with a schematic variable gets the items that an item rule marks as candidates;
  the control states one of them.\<close>

lemma
  fixes T T' :: "'a twin"
  assumes t: "twin T" and c: "comm_group (twin.a T')"
  shows True
proof -
  ML_val \<open>
    val {note, check, finish} = IT.checker \<^theory> "items_register_6.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms t c} \<^context>;
    fun found s = IT.instances ctxt1 s;
    val _ = note ("6: comm_group ?G: " ^ commas (found "comm_group (?G::'a group)"));
    val _ = check "6: control: the stated item is a candidate"
      (member (op =) (found "comm_group (?G::'a group)") "comm_group (twin.a T')");
    val _ = check "6: twin.a T is a candidate"
      (member (op =) (found "comm_group (?G::'a group)") "comm_group (twin.a T)");
    val _ = check "6: twin.b T is a candidate"
      (member (op =) (found "comm_group (?G::'a group)") "comm_group (twin.b T)");
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>B2-1: an item that the gate forms, reached, and that the goal would also expand: it is a
  candidate once, among the facts given.  On graded (hgr.h H), a view at the head, the gate
  refuses the item on the indexed field graded.comp (may_rewrite_at_head answers "may" at a field,
  with or without egz: Items_Steps); the item is formed and found reached.  Mutation: the item
  given twice (the expansion not looking for the row of the item put by the activation) or not
  at all.\<close>

lemma
  fixes H :: "'a hgr"
  assumes g: "graded (hgr.h H)"
  shows True
proof -
  ML_val \<open>
    val {note, check, finish} = IT.checker \<^theory> "items_register_b2.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms g} \<^context>;
    val listed = IT.given ctxt1 "comm_group";
    val _ = note ("B2-1: given: " ^ IT.show_list ctxt1 listed);
    val _ = check "B2-1: the field item on hgr.h H is given once"
      (IT.times ctxt1 listed "comm_group (graded.comp (hgr.h H) ?i)" = 1);
    val _ = check "B2-1: each offered proposition is that of its theorem" (IT.honest listed);
    val _ = finish ();
  \<close>
  show True ..
qed

ML \<open>val _ = finish ()\<close>

end
