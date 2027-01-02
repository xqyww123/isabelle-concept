(*Items with further premises (27 of CONCEPT_DESIGN_B_REASONING.md): which items have an item rule
  of their own with their further premises, which a rule with the same further premises marks
  from C ?S (the second kind), and which register nothing; the registration and its safety,
  judged on each premise; what a fact handed over stores; the search and its effective distances
  (5.3); a further premise that is a concept fact; the candidates of a goal with a schematic
  variable; deletion and names; concept_instance; an item rule and an entailment after one
  another.  The material: concepts whose items have further premises of each shape, and two
  instances, on the world of Items_Base.  What each check checks goes to items_further.out next
  to this theory*)
theory Items_Further
  imports Items_Moved
begin

section \<open>The material\<close>

text \<open>Three instances; the terms of type i, their relations with the extraction rules, rg, crg, the
  instance nn, kc on mk, whose pick the selector Simpset turns into nn.\<close>

concept_instance Zm: monoid
  where carrier = "{0 :: int}" (transparent)  mult = "(*)" (transparent)  one = "0" (transparent)
  sorry

concept_instance Za: comm_group
  where carrier = "{0 :: int}" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  sorry

concept_instance Zf: field
  where monoid = Zm (transparent)  add = Za (transparent)
  sorry

concept 'a rg = rset :: "'a set" + assumes rfin: "finite rset"
concept 'a crg = "'a rg" + assumes rne: "rset \<noteq> {}"

typedecl i

axiomatization ta :: i and tb :: i and ff :: "i \<Rightarrow> i" and hh :: "i \<Rightarrow> i"
  and r0 :: "i \<Rightarrow> bool" and r1 :: "i \<Rightarrow> bool" and sh :: "i \<Rightarrow> bool" and gr :: "i \<Rightarrow> bool"
  and ww :: "i \<Rightarrow> bool"
  and nn :: "i \<Rightarrow> unit rg" and kk :: "i \<Rightarrow> unit rg"
  and pick :: "'x \<Rightarrow> unit rg" and tag :: "'x \<Rightarrow> unit rg"
  where r0_r1: "r0 x \<Longrightarrow> r1 (ff x)"
    and r1_kk: "r1 x \<Longrightarrow> rg (kk x)"
    and ww_kk: "ww x \<Longrightarrow> rg (kk (hh x))"
    and sh_step: "sh (ff x) \<Longrightarrow> sh x"
    and sh_kk: "sh x \<Longrightarrow> rg (kk x)"
    and gr_step: "gr x \<Longrightarrow> gr (ff x)"
    and gr_kk: "gr x \<Longrightarrow> rg (kk x)"

declare r0_r1 [concept_extraction] and r1_kk [concept_extraction] and ww_kk [concept_extraction]
  and sh_step [concept_extraction] and sh_kk [concept_extraction]
  and gr_step [concept_extraction] and gr_kk [concept_extraction]

axiomatization where
  nn_ambient: "concept (nn t) \<Longrightarrow> rg (kk t)"
  and nn_cond: "concept (nn t) \<Longrightarrow> ww t"
  and nn_deep: "concept (nn t) \<Longrightarrow> sh (ff (ff (ff t)))"
  and nn_of_concept: "concept (nn t) \<Longrightarrow> rg (nn t)"

setup \<open>Concept_Package.add_instance_facts \<^const_name>\<open>nn\<close>
  {destructions =
    [("ambient", @{thm nn_ambient}), ("cond", @{thm nn_cond}), ("deep", @{thm nn_deep})],
   of_concept = @{thm nn_of_concept}}\<close>

concept 'a kc = extra :: 'a
  + assumes q: "rg (pick \<S>)" and t: "rg (tag \<S>)"

axiomatization mk :: "i \<Rightarrow> unit kc"
  where pick_mk: "pick (mk t) = nn t"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms pick_mk}))\<close>

axiomatization fi :: "'x \<Rightarrow> i" and fl :: "'x \<Rightarrow> i"
  and sb :: "i \<Rightarrow> i set" and vh :: "(i \<Rightarrow> bool) \<Rightarrow> i \<Rightarrow> bool"
  and ri :: "i \<Rightarrow> bool" and si :: "i \<Rightarrow> bool"
  where vh_out: "vh C x \<Longrightarrow> C x"
    and ri_imp: "ri x \<Longrightarrow> si x \<longrightarrow> ri (ff x)" and ri_kk: "ri x \<Longrightarrow> rg (kk x)"

declare vh_out [concept_extraction] and ri_imp [concept_extraction] and ri_kk [concept_extraction]

text \<open>The concepts of the material, whose lists have 30 items with further premises, and the
  instances Gi of gfam and Ri of rfam.\<close>

concept 'a wk = f :: "'a group" + b :: bool
  + assumes g: "b \<Longrightarrow> Items_Base.group f" and c: "concept f"
    and m: "Items_Base.monoid (group.monoid f)"
concept 'a wl = f :: "'a group" + b :: bool
  + assumes g: "Items_Base.group f" and c: "b \<Longrightarrow> concept f"
concept 'a xq = f :: "nat \<Rightarrow> 'a group" + b :: bool
  + assumes g: "b \<Longrightarrow> Items_Base.group (f 0)" and m: "Items_Base.monoid (group.monoid (f 0))"
concept 'a xp = f :: "nat \<Rightarrow> 'a group" + b :: bool
  + assumes all: "comm_group (f (Suc n))" and un: "b \<Longrightarrow> comm_group (f 0)"
concept 'a gfam = base :: "'a group" + idx :: "nat set" + comp :: "nat \<Rightarrow> 'a group"
  + assumes bg: "comm_group base" and fc: "\<forall>i\<in>idx. comm_group (comp i)"
concept 'a rfam = rbase :: "'a ring" + ridx :: "nat set" + rcomp :: "nat \<Rightarrow> 'a ring"
  + assumes rb: "field rbase" and rf: "\<forall>i\<in>ridx. field (rcomp i)"

concept 'a kp = third :: 'a + assumes h: "ww ta \<Longrightarrow> rg (tag \<S>)"
concept 'a kq = fourth :: 'a + assumes h: "ww ta \<longrightarrow> rg (tag \<S>)"
concept 'a kr = fifth :: 'a + assumes h: "\<And>x. x = fifth \<Longrightarrow> rg (tag \<S>)"
concept 'a kp2 = sixth :: 'a + assumes h: "ww ta \<Longrightarrow> kc (mk ta)"
concept 'a la = "'a rg" + lx :: 'a + lv: "unit kc"
  + assumes la1: "rg (tag \<S>)" and la2: "crg (tag \<S>)" and la3: "ww ta \<longrightarrow> rg (tag \<S>)"
concept 'a kl = lx :: 'a + assumes kl_a: "ri (fl \<S>)"
concept 'a km = lx2 :: 'a + assumes km_a: "\<forall>i\<in>sb (fl \<S>). vh ri i"
concept 'a kpre = lpre :: 'a + assumes kpre_a: "r0 (fi \<S>) \<Longrightarrow> gr (fi \<S>)"

concept_instance Gi: gfam
  where base = Za (transparent)  idx = "{0 :: nat}" (transparent)  comp = "\<lambda>_. Za" (transparent)
  sorry

concept_instance Ri: rfam
  where rbase = Zf (transparent)  ridx = "{0 :: nat}" (transparent)  rcomp = "\<lambda>_. Zf" (transparent)
  sorry

text \<open>The concepts that the tests add.  gfamr, a refinement of gfam without fields, and gfamn, one
  at the type nat gfam: gfam's item rules with the further premise ?x \<in> gfam.idx ?S mark their
  inherited items from C ?S.  gfamx, a descendant with a type of its own: gfam is no ancestor of
  it, and a rule with further premises marks from C ?S alone, not from the item
  gfam (gfamx.gfam ?S), so its inherited items have item rules of their own on the key gfam.comp;
  gfamxr, a refinement of gfamx without fields, is marked by those.  gfamt restates the item of
  gfam under another further premise, ?i < 3, so its rule is no mark for it.  gfam_all adds the
  item without the further premise.  twc has the further premise twc.b ?S, no concept fact; twp has
  Items_Base.group (twp.a ?S), which twp ?S gives along parent edges; twq has
  comm_group (twq.a ?S), which it does not.\<close>

concept 'a gfamr = "'a gfam" + assumes gfr: "True"
concept gfamn = "nat gfam" + assumes gfn: "True"
concept 'a gfamx = "'a gfam" + gx :: 'a
concept 'a gfamxr = "'a gfamx" + assumes gfxr: "True"
concept 'a gfamt = "'a gfam" + assumes gt: "i < 3 \<Longrightarrow> comm_group (gfam.comp \<S> i)"
concept 'a gfam_all = "'a gfam" + assumes ga: "comm_group (gfam.comp \<S> i)"
concept 'a twc = a :: "'a group" + b :: bool + assumes tw: "b \<Longrightarrow> comm_group a"
concept 'a twp = a :: "'a group" + b :: "'a group"
  + assumes tp: "Items_Base.group a \<Longrightarrow> comm_group b"
concept 'a twq = a :: "'a group" + b :: "'a group" + assumes tq: "comm_group a \<Longrightarrow> comm_group b"

ML \<open>
structure IF =
struct

structure R = Concept_Reasoner;

(*what an item of a list has: an item rule of its own (own: the propositions of the item rules),
  a mark by another rule, or neither; "Q " in front of an item with further premises.  A further
  item that is marked and registers nothing is of the second kind*)
fun kind own ({rule, mark}: {rule: thm, mark: string list option}) =
  (if Thm.nprems_of rule > 1 then "Q " else "") ^
  (if member (op aconv) own (Thm.prop_of rule) then "own"
   else if is_some mark then "marked" else "none");

(*the items of the list of the concept c, each with what it has*)
fun kinds_of thy c =
  let
    val name = IT.full thy c;
    val own = map Thm.prop_of (R.item_rules_of thy name);
  in
    R.activation_list thy name |> map (fn item => (Thm.prop_of (#rule item), kind own item))
  end;

(*what the items of c have, sorted: the order of the list does not count*)
fun kinds thy c = sort_strings (map #2 (kinds_of thy c));

(*the same of the items with further premises*)
fun further_kinds thy c = filter (String.isPrefix "Q ") (kinds thy c);

(*what the item of c whose proposition is s has, its schematic variables and types not counted;
  absent where the list has no such item*)
fun kind_of thy c s =
  let val p = IT.shape (IT.prop (Proof_Context.init_global thy) s) in
    the_default "absent"
      (get_first (fn (q, k) => if IT.shape q aconv p then SOME k else NONE) (kinds_of thy c))
  end;

(*the context with facts assumed, as a statement assumes them, their free variables fixed, before
  and after they are handed over to the package*)
fun handed facts ctxt0 =
  let
    val props = Syntax.read_props ctxt0 facts;
    val ctxt1 = fold Proof_Context.augment props ctxt0;
    val (ths, ctxt2) = Assumption.add_assumes (map (Thm.cterm_of ctxt1) props) ctxt1;
  in (ctxt2, R.extract_concepts ths ctxt2) end;

(*the entries that the hand-over put into the context are those of the propositions ss*)
fun puts check name (ctxt0, after) ss =
  let
    val new =
      subtract (op aconv) (#entries (R.contextual_contents ctxt0))
        (#entries (R.contextual_contents after));
  in
    check (name ^ ": the hand-over puts " ^ commas ss ^ " (it puts " ^
        commas (map (IT.show after) new) ^ ")")
      (eq_set (op aconv) (map IT.shape new, map (IT.shape o IT.prop after) ss))
  end;

(*the goals that the search with conditions on s tells, in the context of a search on s as
  concept_fact_tac makes it, the cache of whole searches off*)
fun goals_told ctxt s =
  let
    val p = IT.prop ctxt s;
    val asms = Logic.strip_imp_prems p;
    fun run ctxt' () =
      let
        val prems = map (Thm.assume o Thm.cterm_of ctxt') asms;
        val ctxt'' =
          ctxt'
          |> R.destruct_assms {safe_intro = false, notation = false, masked_entries = false}
            R.Internal_Call prems
          |> Concept_Search.with_premises prems;
        val (_, {goals, ...}) =
          Concept_Search.search_with_counts
            {max_distance = NONE, closing = Concept_Fact.bounded_simplifier ctxt''} ctxt''
            (Logic.strip_imp_concl p);
      in goals end;
  in
    R.without_cache_where (not (null asms)) run
      (Config.put Concept_Search.cache_for_tests false ctxt) ()
  end;

(*the attribute concept_intro del on th, in thy*)
fun delete th thy =
  #2 (Thm.theory_attributes
    (map (Attrib.attribute_global thy) @{attributes [concept_intro del]}) th thy);

(*A tactic that checks the subgoals of an obligation: their conclusions are the propositions
  expected, as they are written, in their order.  A method runs once on a dummy goal when its
  text is read: nothing is checked there*)
fun obligation check name ctxt expected st =
  (if Thm.prop_of st aconv Thm.prop_of (Goal.protect 0 Drule.dummy_thm) then ()
   else
     let
       val concls = map Logic.strip_assums_concl (Thm.prems_of st);
       fun listed [] = "none"
         | listed ss = commas ss;
     in
       check (name ^ ": the obligation is " ^ listed expected ^ " (it is " ^
           listed (map (IT.show ctxt) concls) ^ ")")
         (eq_list (op aconv) (concls, map (IT.prop ctxt) expected))
     end;
   all_tac st);

end
\<close>

ML \<open>val {check, note, finish} = IT.checker \<^theory> "items_further.out"\<close>


section \<open>Test 1: what each item has\<close>

text \<open>Read from the lists: an item rule of its own from item_rules_of, a mark from the constants
  of activation_list; an item with further premises that is marked and is not in item_rules_of
  is of the second kind.  Of the 30 items of the material with further premises, 19 have their
  own item rule and 11 register nothing (their structure terms have no ?S, or their concept is
  the predicate concept); no rule of a concept declared before marks one.
  gfam_all: its item without the further premise has its own item rule; the inherited items with
  it are of the second kind.\<close>

ML \<open>
  val thy = \<^theory>;
  val material =
   [("wk", ["Q own", "Q own", "marked", "marked"]),
    ("wl", ["Q none", "marked", "marked"]),
    ("xq", ["Q own", "Q own", "own"]),
    ("xp", ["Q own", "Q own", "marked", "own"]),
    ("gfam", ["Q own", "Q own", "marked", "own"]),
    ("rfam", ["Q own", "Q own", "Q own", "Q own", "marked", "marked", "marked", "own"]),
    ("kp", ["Q own"]), ("kq", ["Q own"]), ("kr", ["Q own"]),
    ("kp2", replicate 8 "Q none"),
    ("la", ["Q own", "marked", "marked", "marked", "marked", "own"]),
    ("kl", ["Q own", "own"]),
    ("km", ["Q none", "Q none"]),
    ("kpre", ["Q own", "Q own"])];
  val _ = material |> List.app (fn (c, expected) =>
    check ("1: the items of " ^ c ^ ": " ^ commas expected ^ " (" ^ commas (IF.kinds thy c) ^ ")")
      (IF.kinds thy c = sort_strings expected));
  val further = maps (IF.further_kinds thy o #1) material;
  fun count k = length (filter (fn k' => k' = k) further);
  val _ =
    check ("1: the material has 30 items with further premises: 19 with their own item rule, 11 " ^
      "without, none of the second kind (" ^ string_of_int (length further) ^ ": " ^
      string_of_int (count "Q own") ^ ", " ^ string_of_int (count "Q none") ^ ", " ^
      string_of_int (count "Q marked") ^ ")")
      (length further = 30 andalso count "Q own" = 19 andalso count "Q none" = 11 andalso
        count "Q marked" = 0);
  val _ =
    check "1: gfam_all: its item without the further premise has its own item rule"
      (IF.kind_of thy "gfam_all" "gfam_all ?S \<Longrightarrow> comm_group (gfam.comp ?S ?i)" = "own");
  val _ =
    check "1: gfam_all: the inherited item with the further premise is of the second kind"
      (IF.kind_of thy "gfam_all"
        "gfam_all ?S \<Longrightarrow> ?i \<in> gfam.idx ?S \<Longrightarrow> comm_group (gfam.comp ?S ?i)" = "Q marked");
  val _ =
    check ("1: gfam_all: both its items with the further premise are of the second kind (" ^
        commas (IF.further_kinds thy "gfam_all") ^ ")")
      (IF.further_kinds thy "gfam_all" = ["Q marked", "Q marked"]);
\<close>


section \<open>Test 2: the second kind\<close>

text \<open>(a) gfamr and (b) gfamn, at another type: their inherited items with the further premise
  are marked by gfam's item rules and have none of their own.  (c) gfamx: its inherited items
  have item rules of their own on the key gfam.comp and no mark from gfam; gfamxr is marked by
  those of gfamx.  (d) gfamt restates the item under ?i < 3: it has its own item rule, and its
  goal, which gfam's item rule does not prove, is proved.\<close>

ML \<open>
  val thy = \<^theory>;
  fun no_item_rules c = null (IF.R.item_rules_of thy (IT.full thy c));
  fun second_kind name c =
    (check ("2: " ^ name ^ ": its items with the further premise are of the second kind (" ^
        commas (IF.further_kinds thy c) ^ ")")
      (IF.further_kinds thy c = ["Q marked", "Q marked"]);
     check ("2: " ^ name ^ ": it registers no item rule") (no_item_rules c));
  val _ = second_kind "(a) gfamr" "gfamr";
  val _ =
    check "2: (a) gfamr: its item on gfam.comp is marked"
      (IF.kind_of thy "gfamr"
        "gfamr ?S \<Longrightarrow> ?i \<in> gfam.idx ?S \<Longrightarrow> comm_group (gfam.comp ?S ?i)" = "Q marked");
  val _ = second_kind "(b) gfamn, at nat gfam" "gfamn";
  val ctxt = \<^context> |> IM.fixed [("X", "'a gfamx"), ("j", "nat")];
  val _ =
    check ("2: (c) gfamx: its items with the further premise have their own item rules (" ^
        commas (IF.further_kinds thy "gfamx") ^ ")")
      (IF.further_kinds thy "gfamx" = ["Q own", "Q own"]);
  val _ =
    check "2: (c) gfamx: its item rule on the key gfam.comp"
      (IT.has_rule ctxt "comm_group (gfam.comp (gfamx.gfam X) j)"
        "gfamx ?S \<Longrightarrow> ?i \<in> gfam.idx (gfamx.gfam ?S) \<Longrightarrow> comm_group (gfam.comp (gfamx.gfam ?S) ?i)");
  val _ = second_kind "(c) gfamxr, marked by gfamx's item rules" "gfamxr";
  val _ =
    check ("2: (d) gfamt: the inherited items are of the second kind, the restated ones have " ^
        "their own item rules (" ^ commas (IF.further_kinds thy "gfamt") ^ ")")
      (IF.further_kinds thy "gfamt" = ["Q marked", "Q marked", "Q own", "Q own"]);
  (*the list keeps the further premise as written*)
  val ctxt_d = \<^context> |> IM.fixed [("T", "'a gfam"), ("j", "nat")];
  val _ =
    check "2: (d) gfamt: its own item rule under ?i < 3"
      (IT.has_rule ctxt_d "comm_group (gfam.comp T j)"
        "gfamt ?S \<Longrightarrow> ?i < 3 \<Longrightarrow> comm_group (gfam.comp ?S ?i)");
  val _ =
    check "2: (d) gfamt: its goal is proved"
      (IT.proves ctxt_d "gfamt T \<Longrightarrow> j < 3 \<Longrightarrow> comm_group (gfam.comp T j)");
\<close>


section \<open>Test 3: the registration\<close>

text \<open>gfam's item rule with the further premise is one entry at the key gfam.comp, the head of
  its structure term: given, from no rule, at the declaration of gfam, unsafe (gfam.comp ?S ?x
  presupposes no fact).  Beside it the entries with the premise gfam ?S at that key are only the
  base fact concept (gfam.comp ?S ?x) that strengthening gives the rule on group.monoid: the
  conclusion is not taken apart.  twc's item rule is unsafe: twc.b ?S is no concept fact.  twp's
  is safe by the system: twp ?S, which twp.b ?S presupposes, gives twp ?S and
  Items_Base.group (twp.a ?S) along parent edges.  twq's is unsafe: comm_group (twq.a ?S) is a
  concept fact that twq ?S does not give.\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context> |> IM.fixed [("G", "'a gfam"), ("j", "nat")];
  val gfam_rule = "gfam ?S \<Longrightarrow> ?x \<in> gfam.idx ?S \<Longrightarrow> comm_group (gfam.comp ?S ?x)";
  val goal = "comm_group (gfam.comp G j)";
  val pos_gfam = Name_Space.the_entry_pos (Sign.const_space thy) (IT.full thy "gfam");
  val _ =
    (case IM.entries ctxt goal gfam_rule of
      [{rule, safety, pos, ...}] =>
        (check "3: gfam's item rule with the further premise is unsafe" (safety = IF.R.Unsafe);
         check "3: it stands at the declaration of gfam"
           (Position.line_of pos = Position.line_of pos_gfam);
         check "3: it is given, from no rule"
           (case IF.R.entry_sources thy (IF.R.canonical (Thm.prop_of rule)) of
             SOME {rules = [], given = true, ...} => true
           | _ => false))
    | entries =>
        check ("3: gfam's item rule with the further premise is one entry at gfam.comp (" ^
          string_of_int (length entries) ^ ")") false);
  (*the entries at the key whose first premise is gfam on a variable*)
  fun of_gfam ({rule, ...}: IF.R.entry) =
    (case Thm.prems_of rule of
      prem :: _ =>
        (case IF.R.dest_fact thy prem of
          SOME (C, _, Var _) => C = IT.full thy "gfam"
        | _ => false)
    | [] => false);
  val at_key = filter of_gfam (IT.entries_for ctxt goal);
  val expected =
    [gfam_rule, "gfam ?S \<Longrightarrow> ?x \<in> gfam.idx ?S \<Longrightarrow> concept (gfam.comp ?S ?x)"];
  val _ =
    check ("3: at gfam.comp, the entries with the premise gfam ?S are the item rule and the base " ^
        "fact (" ^ commas (map (IT.show ctxt o Thm.prop_of o #rule) at_key) ^ ")")
      (eq_set (op aconv)
        (map (IT.shape o Thm.prop_of o #rule) at_key, map (IT.shape o IT.prop ctxt) expected) andalso
       length at_key = 2);
  val ctxt3 = \<^context> |> IM.fixed [("X", "'a twc"), ("Y", "'a twp"), ("Z", "'a twq")];
  fun safety_of goal rule =
    (case IM.entries ctxt3 goal rule of
      [{safety, ...}] => SOME safety
    | _ => NONE);
  val _ =
    check "3: twc's item rule is unsafe: its further premise twc.b ?S is no concept fact"
      (safety_of "comm_group (twc.a X)" "twc ?S \<Longrightarrow> twc.b ?S \<Longrightarrow> comm_group (twc.a ?S)" =
        SOME IF.R.Unsafe);
  val _ =
    check "3: twp's item rule is safe by the system: twp ?S gives its further premise"
      (safety_of "comm_group (twp.b Y)"
        "twp ?S \<Longrightarrow> Items_Base.group (twp.a ?S) \<Longrightarrow> comm_group (twp.b ?S)" =
        SOME IF.R.Safe_By_System);
  val _ =
    check "3: twq's item rule is unsafe: twq ?S does not give its further premise"
      (safety_of "comm_group (twq.b Z)"
        "twq ?S \<Longrightarrow> comm_group (twq.a ?S) \<Longrightarrow> comm_group (twq.b ?S)" = SOME IF.R.Unsafe);
\<close>

text \<open>An item with a further premise on the term of an instance, group.subg, which has a condition:
  strengthening puts the companion Items_Base.group (group.subg G H) in the place of the rule, as
  it gives the rule back along parent edges (3.6).  prem_sub has the premise form, fam_sub the
  family form.  Their items with further premises have their own item rules, and the goals under
  the further premises are proved.  Without prem_sub.P X the goal is left to the rule of the
  instance, with its condition.\<close>

axiomatization okh :: "'a group \<Rightarrow> 'a set \<Rightarrow> bool"

concept_instance (in group) subg: group
  where carrier = "H" (transparent)  mult = "\<lambda>x y. x" (transparent)  one = "monoid.one (group.monoid \<S>)" (transparent)
    inv = "group.inv \<S>" (transparent)
  if c: "okh \<S> H"
  for H :: "'a set"
  sorry

concept 'a prem_sub = G :: "'a group" + H :: "'a set" + P :: bool
  + assumes ps: "P \<Longrightarrow> Items_Base.monoid (group.monoid (group.subg G H))"
concept 'a fam_sub = G :: "nat \<Rightarrow> 'a group" + H :: "nat \<Rightarrow> 'a set" + I :: "nat set"
  + assumes fs: "\<forall>i\<in>I. Items_Base.group (group.subg (G i) (H i))"

ML \<open>
  val thy = \<^theory>;
  val _ =
    [("prem_sub", ["Q own", "Q own", "Q own", "Q own", "marked", "marked"]),
     ("fam_sub", ["Q own", "Q own", "Q own", "Q own"])]
    |> List.app (fn (c, expected) =>
      check ("3: the items of " ^ c ^ ": " ^ commas expected ^ " (" ^
          commas (IF.kinds thy c) ^ ")")
        (IF.kinds thy c = sort_strings expected));
  val ctxt = \<^context> |> IM.fixed [("X", "'a prem_sub"), ("F", "'a fam_sub"), ("i", "nat")];
  val goal = "Items_Base.monoid (group.monoid (group.subg (prem_sub.G X) (prem_sub.H X)))";
  val _ =
    IM.distance check ctxt "3: prem_sub, under its further premise"
      ("prem_sub X \<Longrightarrow> prem_sub.P X \<Longrightarrow> " ^ goal) "0, proved";
  val _ =
    IM.distance check ctxt "3: prem_sub, without its further premise" ("prem_sub X \<Longrightarrow> " ^ goal)
      "0, left: prem_sub X \<Longrightarrow> okh (prem_sub.G X) (prem_sub.H X)";
  val _ =
    IM.distance check ctxt "3: fam_sub, under its further premise"
      ("fam_sub F \<Longrightarrow> i \<in> fam_sub.I F \<Longrightarrow> " ^
        "Items_Base.monoid (group.monoid (group.subg (fam_sub.G F i) (fam_sub.H F i)))")
      "0, proved";
\<close>


section \<open>Test 4: a fact handed over\<close>

text \<open>On gfam G, rfam R and P \<Longrightarrow> gfam G the items with further premises are passed over: the
  hand-over puts the fact alone.  On wk W and P \<Longrightarrow> wk W neither item of wk with the further
  premise is stored, its first one included, which a rule without the premise reaches.  On the
  instances, P \<Longrightarrow> gfam Gi and P \<Longrightarrow> rfam Ri, the hand-over puts the moved items too, under the
  instance's own fact, as the declaration of the instance has stored them (gfam Gi \<Longrightarrow>
  ?x \<in> gfam.idx Gi \<Longrightarrow> comm_group Za, unsafe, and so on): what the theory has does not count.\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt0 = \<^context>;
  fun hand name facts expected = IF.puts check ("4: " ^ name) (IF.handed facts ctxt0) expected;
  val _ = hand "gfam G" ["gfam (G :: 'a gfam)"] ["gfam G"];
  val _ = hand "rfam R" ["rfam (R :: 'a rfam)"] ["rfam R"];
  val _ = hand "P \<Longrightarrow> gfam G" ["(P :: bool) \<Longrightarrow> gfam (G :: 'a gfam)"] ["P \<Longrightarrow> gfam G"];
  val _ = hand "wk W" ["wk (W :: 'a wk)"] ["wk W"];
  val _ = hand "P \<Longrightarrow> wk W" ["(P :: bool) \<Longrightarrow> wk (W :: 'a wk)"] ["P \<Longrightarrow> wk W"];
  val _ = hand "P \<Longrightarrow> gfam Gi" ["(P :: bool) \<Longrightarrow> gfam Gi"]
    ["P \<Longrightarrow> gfam Gi", "gfam Gi \<Longrightarrow> ?x \<in> gfam.idx Gi \<Longrightarrow> comm_group Za",
     "gfam Gi \<Longrightarrow> comm_group Za"];
  val _ = hand "P \<Longrightarrow> rfam Ri" ["(P :: bool) \<Longrightarrow> rfam Ri"]
    ["P \<Longrightarrow> rfam Ri", "rfam Ri \<Longrightarrow> ?x \<in> rfam.ridx Ri \<Longrightarrow> field Zf", "rfam Ri \<Longrightarrow> field Zf",
     "rfam Ri \<Longrightarrow> ?x \<in> rfam.ridx Ri \<Longrightarrow> comm_group Za", "ring Zf \<Longrightarrow> comm_group Za",
     "rfam Ri \<Longrightarrow> ?x \<in> rfam.ridx Ri \<Longrightarrow> Items_Base.comm_monoid Zm",
     "Items_Base.cring Zf \<Longrightarrow> Items_Base.comm_monoid Zm"];
  val ctxt_thy = Proof_Context.init_global thy;
  fun stored_unsafe goal rule =
    check ("4: the theory has " ^ rule ^ ", unsafe")
      (case IM.entries ctxt_thy goal rule of
        [{safety = IF.R.Unsafe, ...}] => true
      | _ => false);
  val _ =
    stored_unsafe "comm_group Za" "gfam Gi \<Longrightarrow> ?x \<in> gfam.idx Gi \<Longrightarrow> comm_group Za";
  val _ = stored_unsafe "field Zf" "rfam Ri \<Longrightarrow> ?x \<in> rfam.ridx Ri \<Longrightarrow> field Zf";
\<close>


section \<open>Test 5: the search\<close>

text \<open>The effective distances, counted as in 5.3 of CONCEPT_DESIGN_B_REASONING.md: a step that
  leaves conditions adds the distance of its goal and its leap; a leap is 0 for a rule safe by the
  system, else the concept distance and 1 for an unsafe rule; a premise not kept is a leap further.
  gfam's item rule is unsafe: its leap is 1.
  gfam G in hand: its premise is discharged at the match, so with j \<in> gfam.idx G as a premise of
  the goal nothing is left (0); without it the step leaves the condition (0 + 1).  P \<Longrightarrow> gfam G
  in hand: gfam G is a goal a leap further, at 1, and the fact, unsafe, leaves P there (1 + 1);
  without j \<in> gfam.idx G both steps leave conditions (1 + 2).  gfam G not in hand: not proved.
  gfam_all T \<Longrightarrow> comm_group (gfam.comp T j) leaves no condition: gfam_all's own item rule.
  mkg z, of which a rule of the theory gives gfam (mkg z) under Pg z, a fact never handed over:
  with Pg z nothing is left (0); without it the rule, unsafe, leaves Pg z at 1 (1 + 1).
  P \<Longrightarrow> wk W in hand: wk's first item is not stored, so the goal on wk.f under wk.b W goes through
  wk ?S \<Longrightarrow> Items_Base.group (wk.f ?S), with wk W by P \<Longrightarrow> wk W: 3 goals are told (27).\<close>

axiomatization mkg :: "nat \<Rightarrow> 'a gfam" and Pg :: "nat \<Rightarrow> bool"
  where mkg_g: "Pg z \<Longrightarrow> gfam (mkg z)"

declare mkg_g [concept_intro]

ML \<open>
  val ctxt0 = \<^context> |> IM.fixed [("G", "'a gfam"), ("j", "nat")];
  val (_, ctxt_a) = IF.handed ["gfam G"] ctxt0;
  val _ =
    IM.distance check ctxt_a "5: gfam G in hand"
      "j \<in> gfam.idx G \<Longrightarrow> comm_group (gfam.comp G j)" "0, proved";
  val _ =
    IM.distance check ctxt_a "5: gfam G in hand" "comm_group (gfam.comp G j)"
      "1, left: j \<in> gfam.idx G";
  val _ =
    IM.distance check ctxt_a "5: gfam G in hand, the view of the item"
      "Items_Base.comm_monoid (group.monoid (gfam.comp G j))" "1, left: j \<in> gfam.idx G";
  val (_, ctxt_b) = IF.handed ["(P :: bool) \<Longrightarrow> gfam G"] ctxt0;
  val _ =
    IM.distance check ctxt_b "5: P \<Longrightarrow> gfam G in hand"
      "j \<in> gfam.idx G \<Longrightarrow> comm_group (gfam.comp G j)" "2, left: j \<in> gfam.idx G \<Longrightarrow> P";
  val _ =
    IM.distance check ctxt_b "5: P \<Longrightarrow> gfam G in hand" "comm_group (gfam.comp G j)"
      "3, left: P, j \<in> gfam.idx G";
  val _ =
    IM.distance check ctxt0 "5: gfam G not in hand" "comm_group (gfam.comp G j)" "not proved";
  val ctxt_all = \<^context> |> IM.fixed [("T", "'a gfam"), ("j", "nat")];
  val _ =
    IM.distance check ctxt_all "5: gfam_all" "gfam_all T \<Longrightarrow> comm_group (gfam.comp T j)"
      "0, proved";
  (*mkg is a polymorphic constant: without its type at each place, the premise and the conclusion
    of a goal are on two structures*)
  val ctxt_mk = \<^context> |> IM.fixed [("z", "nat"), ("j", "nat")];
  val _ =
    IM.distance check ctxt_mk "5: gfam (mkg z), never handed over"
      "Pg z \<Longrightarrow> j \<in> gfam.idx (mkg z :: 'a gfam) \<Longrightarrow> comm_group (gfam.comp (mkg z :: 'a gfam) j)"
      "0, proved";
  val _ =
    IM.distance check ctxt_mk "5: gfam (mkg z), never handed over"
      "j \<in> gfam.idx (mkg z :: 'a gfam) \<Longrightarrow> comm_group (gfam.comp (mkg z :: 'a gfam) j)"
      "2, left: j \<in> gfam.idx (mkg z) \<Longrightarrow> Pg z";
  val (_, ctxt_w) = IF.handed ["(P :: bool) \<Longrightarrow> wk (W :: 'a wk)"] \<^context>;
  val wk_goal = "P \<Longrightarrow> wk.b W \<Longrightarrow> Items_Base.group (wk.f W)";
  val _ = check "5: P \<Longrightarrow> wk W in hand: the goal on wk.f under wk.b W is proved"
    (IT.proves ctxt_w wk_goal);
  val told = IF.goals_told ctxt_w wk_goal;
  val _ =
    check ("5: P \<Longrightarrow> wk W in hand: the goal on wk.f under wk.b W tells 3 goals (" ^
      string_of_int told ^ ")") (told = 3);
\<close>


section \<open>Test 6: a further premise that is a concept fact\<close>

text \<open>twq's item rule has the further premise comm_group (twq.a ?S).  In hand as written it is
  discharged at the match.  Where the selector Simpset rewrites twq.a (mkq c), the fact in hand is
  filed under its form comm_group (Gq2 c), which the discharge does not meet: the premise as the
  rule writes it is a goal, proved through the goal of its form; the effective distance is the
  same.  A goal whose form differs from its writing counts two (5.2 of
  CONCEPT_DESIGN_B_REASONING.md), so the premise adds two goals (27).\<close>

axiomatization mkq :: "nat \<Rightarrow> 'a twq" and Gq2 :: "nat \<Rightarrow> 'a group"
  where tqa: "twq.a (mkq x) = Gq2 x"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms tqa}))\<close>

ML \<open>
  val (_, ctxt_p) = IF.handed ["twq (T :: 'a twq)", "comm_group (twq.a T)"] \<^context>;
  val (_, ctxt_r) =
    IF.handed ["twq (mkq c :: 'a twq)", "comm_group (twq.a (mkq c :: 'a twq))"]
      (\<^context> |> IM.fixed [("c", "nat")]);
  val goal_p = "comm_group (twq.b T)";
  val goal_r = "comm_group (twq.b (mkq c :: 'a twq))";
  val _ = IM.distance check ctxt_p "6: the further premise in hand" goal_p "0, proved";
  val _ = IM.distance check ctxt_r "6: the further premise rewritten" goal_r "0, proved";
  val (told_p, told_r) = (IF.goals_told ctxt_p goal_p, IF.goals_told ctxt_r goal_r);
  val _ =
    check ("6: in hand the search tells 1 goal (" ^ string_of_int told_p ^ ")") (told_p = 1);
  (*the premise comm_group (twq.a (mkq c)) and the goal of its form comm_group (Gq2 c), which
    through_form of Concept_Search.steps makes a goal of its own*)
  val _ =
    check ("6: rewritten it tells two goals more, 3 (" ^ string_of_int told_r ^ ")")
      (told_r = told_p + 2);
\<close>


section \<open>Test 7: the candidates of a goal with a schematic variable\<close>

text \<open>gfam G in hand: comm_group ?H gets the item of gfam on gfam.base G, which an item rule marks,
  and no item with a further premise.\<close>

ML \<open>
  val (_, ctxt) = IF.handed ["gfam (G :: 'a gfam)"] \<^context>;
  val found = IT.instances ctxt "comm_group (?H :: 'a group)";
  val _ = note ("7: comm_group ?H: " ^ commas found);
  val _ =
    check "7: comm_group (gfam.comp G ?x) is no candidate"
      (not (exists (String.isSubstring "gfam.comp") found));
  val _ =
    check "7: control: comm_group (gfam.base G) is a candidate"
      (member (op =) found "comm_group (gfam.base G)");
  val comp = IT.full \<^theory> "gfam.comp";
  val _ =
    check "7: context_facts gives no item with a further premise"
      (not (exists (Term.exists_Const (fn (c, _) => c = comp) o #1) (IT.given ctxt "comm_group")));
\<close>


section \<open>Test 8: deletion and names\<close>

text \<open>A deletion of the theorem that states gfam's item rule with the further premise warns and
  deletes nothing.  Deleting the rule mkd_g of the user, at whose activation the items with the
  further premise were passed over, leaves nothing of them: no entry mentions mkd, and their
  goal is no longer proved.  gfam.item_rules has gfam's two item rules with the further premise,
  in the order of the list; gfam's item on gfam.base has the name gfam.bg.  wk's first item with
  the further premise states what wk.g states and has that name; wk.item_rules has the other.\<close>

axiomatization mkd :: "nat \<Rightarrow> 'a gfam" and Pd :: "nat \<Rightarrow> bool"
  where mkd_g: "Pd z \<Longrightarrow> gfam (mkd z)"

declare mkd_g [concept_intro]

ML \<open>
  val thy = \<^theory>;
  val gfam_rule = "gfam ?S \<Longrightarrow> ?x \<in> gfam.idx ?S \<Longrightarrow> comm_group (gfam.comp ?S ?x)";
  val gfam_view_rule =
    "gfam ?S \<Longrightarrow> ?x \<in> gfam.idx ?S \<Longrightarrow> Items_Base.comm_monoid (group.monoid (gfam.comp ?S ?x))";
  val (thy8, said) =
    IT.warned (IF.delete (IT.fake thy
      "gfam S \<Longrightarrow> x \<in> gfam.idx S \<Longrightarrow> comm_group (gfam.comp S x)")) thy;
  val _ = note ("8: deleting gfam's item rule: " ^ commas said);
  val _ =
    check "8: deleting gfam's item rule warns Not a declared concept_intro rule"
      (exists (String.isPrefix "Not a declared concept_intro rule:") said);
  val ctxt8 = Proof_Context.init_global thy8 |> IM.fixed [("G", "'a gfam"), ("j", "nat")];
  val _ =
    check "8: the item rule stays"
      (length (IM.entries ctxt8 "comm_group (gfam.comp G j)" gfam_rule) = 1);
  val fixes = [("z", "nat"), ("j", "nat")];
  val goal =
    "Pd z \<Longrightarrow> j \<in> gfam.idx (mkd z :: 'a gfam) \<Longrightarrow> comm_group (gfam.comp (mkd z :: 'a gfam) j)";
  val _ =
    check "8: before mkd_g is deleted, its item's goal is proved"
      (IT.proves (Proof_Context.init_global thy |> IM.fixed fixes) goal);
  val thy_d = IF.delete @{thm mkd_g} thy;
  val mkd = IT.full thy "mkd";
  val _ =
    check "8: after mkd_g is deleted, no entry of the theory mentions mkd"
      (not (exists (Term.exists_Const (fn (c, _) => c = mkd)) (IF.R.theory_propositions thy_d)));
  val _ =
    check "8: after mkd_g is deleted, its item's goal is not proved"
      (not (IT.proves (Proof_Context.init_global thy_d |> IM.fixed fixes) goal));
  val ctxt = Proof_Context.init_global thy;
  fun fact C a = Global_Theory.get_thms thy (Long_Name.append (IT.full thy C) a);
  val shapes = map (IT.shape o Thm.prop_of);
  val _ =
    check "8: gfam.item_rules has the two item rules with the further premise, in order"
      (eq_list (op aconv)
        (shapes (fact "gfam" Concept_Package.item_rules),
         map (IT.shape o IT.prop ctxt) [gfam_rule, gfam_view_rule]));
  val _ =
    check "8: gfam's item on gfam.base has the name gfam.bg"
      (member (op aconv) (map Concept_Reasoner.rule_prop (IF.R.item_rules_of thy (IT.full thy "gfam")))
        (Concept_Reasoner.rule_prop (hd (fact "gfam" "bg"))));
  val wk_first = "wk ?S \<Longrightarrow> wk.b ?S \<Longrightarrow> Items_Base.group (wk.f ?S)";
  val wk_other = "wk ?S \<Longrightarrow> wk.b ?S \<Longrightarrow> Items_Base.monoid (group.monoid (wk.f ?S))";
  (*wk.g states wk's first item with the premise wk.b ?S*)
  val _ =
    check "8: wk's first item with the further premise has the name wk.g"
      (eq_list (op aconv) (shapes (fact "wk" "g"), [IT.shape (IT.prop ctxt wk_first)]));
  val _ =
    check "8: wk.item_rules has wk's other item with the further premise alone"
      (eq_list (op aconv)
        (shapes (fact "wk" Concept_Package.item_rules), [IT.shape (IT.prop ctxt wk_other)]));
\<close>


section \<open>Test 9: concept_instance\<close>

text \<open>An instance of rholder whose field is rfam.rcomp R0, rfam R0 a fact of the theory.  Stage one
  leaves field (rfam.rcomp R0 0) as it is, for rfam's item rule can be used on it.  Where
  0 \<in> rfam.ridx R0 closes, stage two proves it, at effective distance 0, and the obligation has
  no subgoal; the item rule is unsafe, so on R1, where the condition does not close, the user
  gets field (rfam.rcomp R1 0) as it is written, not taken apart.\<close>

(*a field rh :: "'a ring" would be a view, rewritten to its source s only where concept s is found,
  which needs the open condition too: stage one takes it apart (design C 6.2, 8.4)*)
concept 'a rholder = rh :: "nat \<Rightarrow> 'a ring" + assumes rhf: "field (rh 0)"

axiomatization R0 :: "nat rfam" and R1 :: "nat rfam"
  where rf0: "rfam R0" and rf1: "rfam R1" and rf0_idx: "0 \<in> rfam.ridx R0"

declare rf0 [concept_intro] and rf1 [concept_intro] and rf0_idx [simp]

concept_instance Hr0: rholder where rh = "rfam.rcomp R0" (transparent)
  apply (tactic \<open>IF.obligation check "9: on R0, where the condition closes" \<^context> []\<close>)
  sorry

concept_instance Hr1: rholder where rh = "rfam.rcomp R1" (transparent)
  apply (tactic \<open>IF.obligation check "9: on R1, where it does not" \<^context>
    ["field (rfam.rcomp R1 0)"]\<close>)
  sorry


section \<open>Test 12: an item rule, then an entailment\<close>

text \<open>gfamt restates the item of gfam under ?i < 3; gk_t, an entailment, gives gfamt s from gfamk
  s, which does not give it by the definitions.  Handed over on a variable s, gfamk s is put
  alone.  The goal of the restated item is proved through gfamt's item rule and gk_t, gfamt s a
  goal that gk_t closes from gfamk s in hand: no step leaves a condition (0).  With P \<Longrightarrow> gfamk s
  in hand: the item rule, unsafe, puts gfamt s a leap further, at 1; gk_t, unsafe, puts gfamk s
  at 2; the fact, unsafe, leaves P there (2 + 1): the leaps of the three steps added.\<close>

concept 'a gfamk = "'a gfam" + assumes gk: "True"

axiomatization where gk_t: "gfamk G \<Longrightarrow> gfamt G"

declare gk_t [concept_intro]

ML \<open>
  val ctxt0 = \<^context> |> IM.fixed [("s", "'a gfam"), ("j", "nat")];
  val goal = "j < 3 \<Longrightarrow> comm_group (gfam.comp s j)";
  val handed = IF.handed ["gfamk s"] ctxt0;
  val _ = IF.puts check "12: gfamk s" handed ["gfamk s"];
  val _ = IM.distance check (#2 handed) "12: gfamk s in hand" goal "0, proved";
  val premised = IF.handed ["(P :: bool) \<Longrightarrow> gfamk s"] ctxt0;
  val _ = IF.puts check "12: P \<Longrightarrow> gfamk s" premised ["P \<Longrightarrow> gfamk s"];
  val _ =
    IM.distance check (#2 premised) "12: P \<Longrightarrow> gfamk s in hand" goal "3, left: j < 3 \<Longrightarrow> P";
\<close>


section \<open>The supplementary activation: the items compared without the facts' premises (25)\<close>

text \<open>The supplementary activation leaves out an item of the new concept's list where the list
  of the result's concept has the same proposition on the result's term; the premises of the two
  facts are not compared (31.2).  kz's item flag \<Longrightarrow> cgf (pk S) is written by the
  selector Simpset as flag \<Longrightarrow> cgf (cu m), cu an instance of comm_group: on the entry
  flag \<Longrightarrow> comm_group (cu m) the item comm_monoid (group.monoid S) of comm_group's list
  is activated, which cgf's list has only under flag, and comm_group (cu m) \<Longrightarrow>
  comm_monoid m is stored beside flag \<Longrightarrow> comm_monoid m.  The other direction: kz2's item
  flag \<Longrightarrow> comm_group (pk2 S), cv an instance of cgf2, whose list has that item under
  flag where comm_group's has it without: \<lbrakk>cgf2 (cv m); flag\<rbrakk> \<Longrightarrow> comm_monoid m
  is stored.  concept_fact leaves flag on comm_monoid m in each.\<close>

axiomatization flag :: bool

setup \<open>IT.inst "cu" ["'a"] "comm_group" [("M", "'a monoid")]
  [("carrier", "unit_set M"), ("mult", "monoid.mult M"), ("one", "monoid.one M"),
   ("inv", "unit_inv M")]
  ["comm_monoid M"]\<close>
setup \<open>IT.inst_facts "cu" [("host_cu", "concept (cu M) \<Longrightarrow> comm_monoid M")]
  "concept (cu M) \<Longrightarrow> comm_group (cu M)" "comm_monoid M \<Longrightarrow> comm_group (cu M)"\<close>

concept 'a cgf = "'a group" + assumes cgfh: "flag \<Longrightarrow> comm_monoid (group.monoid \<S>)"
concept 'a cgf2 = "'a group" + assumes cgf2h: "flag \<Longrightarrow> comm_monoid (group.monoid \<S>)"

setup \<open>IT.inst "cv" ["'a"] "cgf2" [("M", "'a monoid")]
  [("carrier", "unit_set M"), ("mult", "monoid.mult M"), ("one", "monoid.one M"),
   ("inv", "unit_inv M")]
  ["comm_monoid M"]\<close>
setup \<open>IT.inst_facts "cv" [("host_cv", "concept (cv M) \<Longrightarrow> comm_monoid M")]
  "concept (cv M) \<Longrightarrow> cgf2 (cv M)" "comm_monoid M \<Longrightarrow> cgf2 (cv M)"\<close>

axiomatization pk :: "'x \<Rightarrow> unit group" and pk2 :: "'x \<Rightarrow> unit group"

concept 'a kz = extra :: 'a + assumes kzh: "flag \<Longrightarrow> cgf (pk \<S>)"
concept 'a kz2 = extra2 :: 'a + assumes kz2h: "flag \<Longrightarrow> comm_group (pk2 \<S>)"

axiomatization mkz :: "unit monoid \<Rightarrow> unit kz" and mkz2 :: "unit monoid \<Rightarrow> unit kz2"
  where pk_mkz: "pk (mkz M) = cu M" and pk2_mkz2: "pk2 (mkz2 M) = cv M"
    and gm_cu: "group.monoid (cu M) = M" and gm_cv: "group.monoid (cv M) = M"

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset
  (Simplifier.add_simps @{thms pk_mkz pk2_mkz2 gm_cu gm_cv}))\<close>

lemma
  fixes m :: "unit monoid"
  shows True
proof -
  ML_val \<open>
    fun leaves ctxt s =
      Concept_Fact.concept_fact_tac
        {instantiate = false, conditions = true, max_distance = NONE, warn_goal_limit = false}
        ctxt 1 (Goal.init (Thm.cterm_of ctxt (IT.prop ctxt s)))
      |> Seq.list_of |> map (map (IT.show ctxt) o Thm.prems_of);
    val _ =
      [("kz (mkz m)", "comm_group (cu m) \<Longrightarrow> comm_monoid m"),
       ("kz2 (mkz2 m)", "\<lbrakk>cgf2 (cv m); flag\<rbrakk> \<Longrightarrow> comm_monoid m")]
      |> List.app (fn (fact, entry) =>
        let val ctxt = IT.assumed_at_limit 100 \<^context> fact in
          check ("supplement, " ^ fact ^ ": " ^ entry ^ " is stored")
            (IT.has_rule ctxt "comm_monoid m" entry);
          check ("supplement, " ^ fact ^ ": flag \<Longrightarrow> comm_monoid m is stored")
            (IT.has_rule ctxt "comm_monoid m" "flag \<Longrightarrow> comm_monoid m");
          check ("supplement, " ^ fact ^ ": concept_fact leaves flag on comm_monoid m")
            (leaves ctxt "comm_monoid m" = [["flag"]])
        end);
  \<close>
  show True ..
qed

ML \<open>finish ()\<close>

end
