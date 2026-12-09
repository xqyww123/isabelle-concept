(*Candidate lists in order (CONCEPT_ITEM_RULES_PLAN.md 6, test 6 of 13): case 2 of M6 in both
  orders of the facts; a fact's own row and the items expanded on it; a fact of the theory stated
  in a proof (17c).  The lists, in full and in order, and what each check checks go to
  items_t2_*.out next to this theory*)
theory Items_T2
  imports Items_Base
begin

section \<open>Case 2 of M6, in both orders\<close>

text \<open>twin T together with a stated comm_group (twin.a T).  The stated item has a usable stated
  row under its own key (P, P), so the expansion leaves the item out: among the facts given
  (stated = false) twin.a T is not there, twin.b T is, once; among the stated it is, once.  The
  order of the goal's candidates is written to the output.  Mutation: the expansion not looking
  for the row of the item's own: twin.a T given.\<close>

lemma
  fixes T :: "'a twin"
  assumes t: "twin T" and c: "comm_group (twin.a T)"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_t2_m6.out";
    fun run label ths =
      let
        val ctxt1 = Concept_Reasoner.extract_concepts ths \<^context>;
        val given = IT.given ctxt1 "comm_group";
        val stated = IT.facts true ctxt1 "comm_group";
        val _ = note ("M6-2 " ^ label ^ ": given: " ^ IT.show_list ctxt1 given);
        val _ = note ("M6-2 " ^ label ^ ": stated: " ^ IT.show_list ctxt1 stated);
        val _ = note ("M6-2 " ^ label ^ ": comm_group ?G: " ^
          commas (IT.instances ctxt1 "comm_group (?G :: 'a group)"));
        val _ = check ("M6-2 " ^ label ^ ": twin.a T not given")
          (IT.times ctxt1 given "comm_group (twin.a T)" = 0);
        val _ = check ("M6-2 " ^ label ^ ": twin.b T given once")
          (IT.times ctxt1 given "comm_group (twin.b T)" = 1);
        val _ = check ("M6-2 " ^ label ^ ": twin.a T stated once")
          (IT.times ctxt1 stated "comm_group (twin.a T)" = 1);
        val _ = check ("M6-2 " ^ label ^ ": each offered proposition is that of its theorem")
          (IT.honest given andalso IT.honest stated);
      in () end;
    val _ = run "twin first" @{thms t c};
    val _ = run "stated item first" @{thms c t};
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>A fact's own row and its expanded items meet\<close>

text \<open>cgt2 (kx c) is derived (from r0x c by the extraction rule r0x_cgt2), so it is a given row of
  its own, a candidate for comm_group (cgt2 gives comm_group along a parent edge), and its list has
  two items that cgt2's item rules mark, on cgt2.a2 and cgt2.b2, which the fast step passes over
  (kx is an ordinary constant).  The expansion gives in front of the fact the items on its form,
  the last of the list first (context_facts): b2, then a2, then the fact.  Mutations: the order at
  the cons in candidates swapped (the fact before its items); rev items dropped in the expansion
  (a2 before b2).\<close>

concept 'a cgt2 = "'a comm_group" + a2 :: "'a group" + b2 :: "'a group"
  + assumes ca: "comm_group a2" and cb: "comm_group b2"

axiomatization r0x :: "'b \<Rightarrow> bool" and kx :: "'b \<Rightarrow> 'b cgt2"
  where r0x_cgt2: "r0x x \<Longrightarrow> cgt2 (kx x)"

declare r0x_cgt2 [concept_extraction]

lemma
  fixes c :: 'b
  assumes r: "r0x c"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_t2_order.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms r} \<^context>;
    val given = IT.given ctxt1 "comm_group";
    val _ = note ("order: given: " ^ IT.show_list ctxt1 given);
    val _ = note ("order: comm_group ?G: " ^ commas (IT.instances ctxt1 "comm_group (?G :: 'b group)"));
    val b = IT.place ctxt1 given "comm_group (cgt2.b2 (kx c))";
    val a = IT.place ctxt1 given "comm_group (cgt2.a2 (kx c))";
    val own = IT.place ctxt1 given "cgt2 (kx c)";
    val _ = note ("order: places b2 " ^ string_of_int b ^ ", a2 " ^ string_of_int a ^ ", the fact " ^
      string_of_int own);
    val _ = check "order: the three are given" (b >= 0 andalso a >= 0 andalso own >= 0);
    val _ = check "order: b2, then a2, then the fact" (b < a andalso a < own);
    val _ = check "order: each offered proposition is that of its theorem" (IT.honest given);
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>17c extended: a fact of the theory\<close>

text \<open>twin T0 is a concept_intro rule of the theory.  comm_group ?G has no candidate at theory
  level and none in a proof without assumptions; once twin T0 is stated in a proof, both items are
  given, once each (the expansion of the stated fact).  This is one of the differences that 6 of
  the plan lists: a fact already in the theory, stated in a proof, gives the items of its list;
  before item rules none was given.\<close>

axiomatization T0 :: "nat twin" where t0: "twin T0"

declare t0 [concept_intro]

ML \<open>
  val {note, check, finish} = IT.checker \<^theory> "items_t2_17c.out";
  val found = IT.instances \<^context> "comm_group (?G :: nat group)";
  val _ = note ("17c theory: comm_group ?G: " ^ commas found);
  val _ = check "17c theory: no candidate" (null found);
  val _ = finish ();
\<close>

lemma True
proof -
  ML_val \<open>
    val {note, check, finish} = IT.checker \<^theory> "items_t2_17cp.out";
    val found = IT.instances \<^context> "comm_group (?G :: nat group)";
    val _ = note ("17c proof: comm_group ?G: " ^ commas found);
    val _ = check "17c proof without assumptions: no candidate" (null found);
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms t0} \<^context>;
    val stated = IT.instances ctxt1 "comm_group (?G :: nat group)";
    val given = IT.given ctxt1 "comm_group";
    val _ = note ("17c proof, twin T0 stated: comm_group ?G: " ^ commas stated);
    val _ = note ("17c proof, twin T0 stated: given: " ^ IT.show_list ctxt1 given);
    val both =
      IT.times ctxt1 given "comm_group (twin.a T0)" = 1 andalso
      IT.times ctxt1 given "comm_group (twin.b T0)" = 1 andalso length given = 2;
    val _ = check "17c, twin T0 stated, a listed difference: both items given once" both;
    val _ = finish ();
  \<close>
  show True ..
qed

end
