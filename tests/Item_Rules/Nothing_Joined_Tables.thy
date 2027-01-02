(*What the table of a theory has of a theorem (13.3, 22, 28, 31 and 32.4 of
  CONCEPT_DESIGN_B_REASONING.md).  A theorem with a concept premise that is declared concept_intro
  is a rule, stored as it stands; one without, and every theorem that is handed over, is taken
  apart; and forward-use rules, rules about an arbitrary structure and entailments add nothing
  below either.  So the table is one whatever the order in which a theorem is declared, handed
  over and completed, also by merges, but for what completes a simplified shape (5.10), and
  nothing of a deleted rule is left.  The theories are
  made in ML below this one, but for the last section: what a concept, an instance, a rewrite, an
  import, a relation handed over and a strengthened rule each store*)
theory Nothing_Joined_Tables
  imports Nothing_Joined_World
begin

ML \<open>S1.start \<^theory>; open NJ\<close>


section \<open>A rule and a fact\<close>

text \<open>The theorems of one premise each: a concept fact; a concept fact under a quantifier and a
  premise of its own; a condition; a condition that is a relation; and none\<close>

consts ns :: "nat \<Rightarrow> (nat \<Rightarrow> int group) \<Rightarrow> int nest"  Rs :: "nat \<Rightarrow> int group \<Rightarrow> bool"
  nr :: "int group \<Rightarrow> int nest"

axiomatization
  where ns_p: "nest.p (ns n S) = pair (Ga (S 0)) (Gb (S n))"
    and nr_p: "nest.p (nr G) = pair (Ga G) (Gb G)"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms ns_p nr_p}))\<close>

lemma nest_ns: "(\<And>i. i < n \<Longrightarrow> group (S i)) \<Longrightarrow> nest (ns n S)" sorry
lemma nest_nr: "Rs n G \<Longrightarrow> nest (nr G)" sorry

ML \<open>
  val base = \<^theory>;
  (*what is taken out of a theorem with premises stands under its own fact*)
  fun parts conclusion premise (G, K) =
    map (if premise = "" then I else prefix (conclusion ^ " \<Longrightarrow> "))
      ["twin (pair (" ^ G ^ ") (" ^ K ^ "))", "comm_group (" ^ G ^ ")", "comm_group (" ^ K ^ ")"];
  val theorems =
    [("nest_nw", "group G \<Longrightarrow> ", "nest (nw G)", ("Ga G", "Gb G"), false),
     ("nest_ns", "(\<And>i. i < n \<Longrightarrow> group (S i)) \<Longrightarrow> ", "nest (ns n S)", ("Ga (S 0)", "Gb (S n)"), false),
     ("nest_mz", "0 < n \<Longrightarrow> ", "nest (mz n)", ("Fa n", "Fb n"), true),
     ("nest_nr", "Rs n G \<Longrightarrow> ", "nest (nr G)", ("Ga G", "Gb G"), true),
     ("nest_mz0", "", "nest (mz k0)", ("Fa k0", "Fb k0"), true)];
  val _ =
    theorems |> List.app (fn (name, premise, conclusion, ps, fact) =>
      let
        val alone = [premise ^ conclusion];
        val whole = alone @ parts conclusion premise ps;
        val check = check_step base;
        val declared = check (name ^ " declared") (intro name) base (if fact then whole else alone);
      in
        check (name ^ " handed over") (handed name) base whole;
        check (name ^ " handed over after its declaration") (handed name) declared
          (if fact then [] else parts conclusion premise ps);
        check_added base (name ^ " deleted after its declaration: what is left") base
          (delete name declared) (if fact then parts conclusion premise ps else [])
      end);
\<close>


section \<open>With the other rules there\<close>

text \<open>A rule about an arbitrary structure is an entry by itself, an entailment and a forward-use
  rule are none; declared before or after the theorems they add nothing below them\<close>

ML \<open>
  val base = \<^theory>;
  val rules = [intro "richI", intro "konstI", extraction "fw"];
  val theorems =
    [intro "nest_nw", intro "twin_rw", intro "nest_mz", intro "twin_mr", handed "nest_nw",
     handed "twin_rw"];
  val richI = "twin T \<Longrightarrow> Qt T \<Longrightarrow> rich T";
  val _ = check_step base "a rule about an arbitrary structure" (intro "richI") base [richI];
  val _ = check_step base "the same by concept_extraction" (extraction "richI") base [richI];
  val _ = check_step base "an entailment" (intro "konstI") base [];
  val _ = check_step base "the same by concept_extraction" (extraction "konstI") base [];
  val _ = check_step base "a forward-use rule" (extraction "fw") base [];
  val with_theorems = S1.child "NJ_T_Theorems" [base] (fold I theorems);
  val with_rules = S1.child "NJ_T_Rules" [base] (fold I rules);
  val last = S1.child "NJ_T_Last" [base] (fold I (theorems @ rules));
  val _ = check_added base "the rules after the theorems" with_theorems last [richI];
  val _ =
    S4.check_tables base "the rules and the theorems"
      [("the rules last", last),
       ("the rules first", S1.child "NJ_T_First" [base] (fold I (rules @ theorems))),
       ("the rules' parent last", S1.child "NJ_T_Merge" [with_theorems, with_rules] I),
       ("the rules' parent first", S1.child "NJ_T_Merge_Rev" [with_rules, with_theorems] I)];
  val _ =
    [("richI", "concept_intro del"), ("richI", "concept_extraction del"),
     ("konstI", "concept_intro del"), ("konstI", "concept_extraction del"),
     ("fw", "concept_extraction del")]
    |> List.app (fn (name, text) =>
      let val deleted = declared text name last in
        check_added base (name ^ " [" ^ text ^ "]: nothing else goes") deleted last
          (if name = "richI" then [richI] else []);
        check_added base (name ^ " [" ^ text ^ "]: nothing comes") last deleted []
      end);
\<close>


section \<open>Declared, handed over and completed, in every order\<close>

text \<open>One theorem is declared (D), handed over (G) and completed by an equation (E).  The parts of
  its completion are from the clauses of an instance (va, which becomes pair) and from an
  activation (vb, which becomes nw or mz); nest_nw and nest_mz0 have no equation.  Of each kind
  one is a rule and one a fact.  Handed over, a theorem has one table in every order, and with
  its declaration too; once that is deleted, the table is that of the theorem handed over\<close>

consts va :: "int group \<Rightarrow> int twin"  vb :: "int group \<Rightarrow> int nest"
  vc :: "nat \<Rightarrow> int twin"  vd :: "nat \<Rightarrow> int nest"

lemma twin_va: "group G \<Longrightarrow> twin (va G)" sorry
lemma nest_vb: "group G \<Longrightarrow> nest (vb G)" sorry
lemma twin_vc: "0 < n \<Longrightarrow> twin (vc n)" sorry
lemma nest_vd: "0 < n \<Longrightarrow> nest (vd n)" sorry
lemma va_eq: "va zG = pair (Ga zG) (Gb zG)" sorry
lemma vb_eq: "vb zG = nw zG" sorry
lemma vc_eq: "vc k0 = pair (Fa k0) (Fb k0)" sorry
lemma vd_eq: "vd k0 = mz k0" sorry

ML \<open>
  val base = \<^theory>;
  (*the theories with the steps of these letters, and with those of two parents, in both orders*)
  fun theories name equations =
    let
      fun step #"D" = intro name
        | step #"G" = handed name
        | step _ = fold equation equations;
      fun made s = S1.child ("NJ_" ^ name ^ "_" ^ s) [base] (fold step (String.explode s));
      fun merged (s, t) =
        [(s, t), (t, s)] |> map (fn (s', t') =>
          ("merge " ^ s' ^ " " ^ t', S1.child ("NJ_" ^ name ^ "_M") [made s', made t'] I));
    in fn (orders, merges) => map (`I #> apsnd made) orders @ maps merged merges end;
  val _ =
    [("twin_va", ["va_eq"], "group zG \<Longrightarrow> comm_group (Ga zG)"),
     ("nest_vb", ["vb_eq"], "group zG \<Longrightarrow> comm_group (Ga zG)"),
     ("twin_vc", ["vc_eq"], "0 < k0 \<Longrightarrow> comm_group (Fa k0)"),
     ("nest_vd", ["vd_eq"], "0 < k0 \<Longrightarrow> comm_group (Fa k0)"),
     ("nest_nw", [], "group G \<Longrightarrow> comm_group (Ga G)"),
     ("nest_mz0", [], "comm_group (Fa k0)")]
    |> List.app (fn (name, equations, part) =>
      let
        val made = theories name equations;
        val handed_over = made (["GE", "EG"], [("G", "E")]);
        val both =
          made
            (["DGE", "DEG", "GDE", "GED", "EDG", "EGD"],
             [("DE", "G"), ("D", "GE"), ("DG", "E")]);
        val (_, first) = hd handed_over;
        val ctxt = Proof_Context.init_global first;
      in
        S1.pass base (S1.proves ctxt part = "proved") [name, "what it gives is there", part];
        S4.check_tables base (name ^ " handed over") handed_over;
        S4.check_tables base (name ^ " declared and handed over") both;
        check_added base (name ^ ": declared too, no other entry") first (#2 (hd both)) [];
        S4.check_tables base (name ^ " no more declared")
          (hd handed_over :: map (apsnd (delete name)) both);
        S4.check_tables base (name ^ " declared") (made (["DE", "ED"], [("D", "E")]))
      end);
\<close>
text \<open>The simplified shape of an entry is stored beside it, and only a later equation completes it.
  Where the theorem gives the shape too, it is completed as any other, in either order\<close>

consts ve :: "nat \<Rightarrow> int group"  vf :: "int group \<Rightarrow> int group"

lemma shape_last: "comm_group (vf (ve (0 + n))) \<and> comm_group (vf (ve n))" sorry
lemma shape_first: "comm_group (vf (ve n)) \<and> comm_group (vf (ve (0 + n)))" sorry
lemma vf_eq: "vf (ve 0) = zG" sorry

ML \<open>
  val base = \<^theory>;
  val theories =
    ["shape_last", "shape_first"] |> maps (fn name =>
      [(name ^ ", the equation first", base |> equation "vf_eq" |> handed name),
       (name ^ ", the equation last", base |> handed name |> equation "vf_eq")]);
  val _ =
    check_added base "an entry and its simplified shape" base (#2 (hd theories))
      ["comm_group (vf (ve (0 + n)))", "comm_group (vf (ve n))", "comm_group zG"];
  val _ = S4.check_tables base "an entry and its simplified shape" theories;
\<close>


section \<open>What the other declarations store\<close>

text \<open>Each at a table that has the other rules and a rule on nest.p (hn G), and compared whole with
  the one before it.  What the definitions give at a structure of the package is stored, and the
  completions of what the table has; nothing of the other rules, and nothing below the rules
  twin_hn and nest_xr or a copy of them\<close>

declare richI [concept_intro] and konstI [concept_intro] and fw [concept_extraction]

consts mk :: "nat \<Rightarrow> int group \<Rightarrow> int group"  hn :: "int group \<Rightarrow> int nest"
  Rl :: "nat \<Rightarrow> int twin \<Rightarrow> bool"  mix :: "int group \<Rightarrow> int group \<Rightarrow> int group"
  Ha :: "int group \<Rightarrow> int group"  xr :: "nat \<Rightarrow> int group"

lemma twin_hn [concept_intro]: "comm_group G \<Longrightarrow> twin (nest.p (hn G))" sorry
lemma Rl_mix [concept_extraction]: "Rl n (pair G K) \<Longrightarrow> comm_group (mix G K)" sorry

ML \<open>val start = \<^theory>\<close>
concept 'a wnest = w: "'a nest"
ML \<open>
  val _ =
    check_added start "a concept with a view" start \<^theory>
      ["wnest S \<Longrightarrow> nest (wnest.w S)", "concept (wnest.w S)"];
  val start = \<^theory>;
\<close>

concept 'a two = g: "'a group" + h: "'a group" + assumes gh: "twin (pair g h)"
ML \<open>
  val _ =
    check_added start "a concept with an item" start \<^theory>
      (["twin (pair (two.g S) (two.h S))", "comm_group (two.g S)", "group (two.g S)",
        "comm_group (two.h S)", "group (two.h S)"] |> map (prefix "two S \<Longrightarrow> ") |>
       append ["concept (two.g S)", "concept (two.h S)"]);
  val start = \<^theory>;
\<close>

concept_instance tn: nest
  where p = "pair (mk 3 G) (mk 4 G)" (transparent)
  if c: "twin (pair (mk 3 G) (mk 4 G))"
  for G :: "int group"
  sorry
ML \<open>
  (*what the definitions give of nest (tn G), under that fact and under concept (tn G), and the
    completions of the rule of pair by the equation of tn*)
  val items =
    ["twin (pair (mk 3 G) (mk 4 G))", "comm_group (mk 3 G)", "comm_group (mk 4 G)"];
  val _ =
    check_added start "an instance with a condition" start \<^theory>
      (["twin (pair (mk 3 G) (mk 4 G)) \<Longrightarrow> nest (tn G)",
        "concept (pair (mk 3 G) (mk 4 G)) \<Longrightarrow> twin (pair (mk 3 G) (mk 4 G))",
        "concept (pair (mk 3 G) (mk 4 G)) \<Longrightarrow> nest (tn G) \<Longrightarrow> twin (pair (mk 3 G) (mk 4 G))"] @
       map (prefix "nest (tn G) \<Longrightarrow> ") items @ map (prefix "concept (tn G) \<Longrightarrow> ") items);
  val start = \<^theory>;
\<close>

concept_instance tr: wnest
  where w = "hn G" (transparent)
  rewrites tr_p: "nest.p (hn G) = pair (mk 5 G) (mk 6 G)"
  if Q: "Qt G" and N: "nest (hn G)"
  for G :: "int group"
  sorry
ML \<open>
  val items =
    ["twin (pair (mk 5 G) (mk 6 G))", "comm_group (mk 5 G)", "comm_group (mk 6 G)"];
  val _ =
    check_added start "an instance with a rewrite" start \<^theory>
      (["Qt G \<Longrightarrow> nest (hn G) \<Longrightarrow> wnest (tr G)", "wnest (tr G) \<Longrightarrow> nest (hn G)",
        "concept (tr G) \<Longrightarrow> nest (hn G)", "concept (hn G) \<Longrightarrow> wnest (tr G) \<Longrightarrow> nest (hn G)",
        "concept (hn G) \<Longrightarrow> concept (hn G)",
        "concept (tr G) \<Longrightarrow> comm_group G \<Longrightarrow> twin (pair (mk 5 G) (mk 6 G))"] @
       map (prefix "concept (tr G) \<Longrightarrow> ") items @
       map (prefix "concept (tr G) \<Longrightarrow> nest (hn G) \<Longrightarrow> ") items);
  val start = \<^theory>;
\<close>

lemma (in wnest) nest_xr [concept_intro, concept_export]: "group (xr n) \<Longrightarrow> nest (mz n)" sorry
ML \<open>
  val _ =
    check_added start "a rule of a concept, and its copy at an instance" start \<^theory>
      ["wnest S \<Longrightarrow> group (xr n) \<Longrightarrow> nest (mz n)", "concept (tr G) \<Longrightarrow> group (xr n) \<Longrightarrow> nest (mz n)"];
  val start = \<^theory>;
\<close>

concept_instance tv: wnest
  where w = "nw G" (transparent)
  if N: "nest (nw G)"
  for G :: "int group"
  sorry
ML \<open>
  val _ =
    check_added start "an instance after that rule" start \<^theory>
      ["nest (nw G) \<Longrightarrow> wnest (tv G)", "wnest (tv G) \<Longrightarrow> nest (nw G)", "concept (tv G) \<Longrightarrow> nest (nw G)",
       "concept (nw G) \<Longrightarrow> wnest (tv G) \<Longrightarrow> nest (nw G)", "concept (nw G) \<Longrightarrow> concept (nw G)",
       "nest (nw G) \<Longrightarrow> twin (pair (Ga G) (Gb G))", "nest (nw G) \<Longrightarrow> comm_group (Ga G)",
       "nest (nw G) \<Longrightarrow> comm_group (Gb G)", "concept (tv G) \<Longrightarrow> group (xr n) \<Longrightarrow> nest (mz n)"];
  val start = \<^theory>;
\<close>

text \<open>The copy at tc, an instance without conditions, has no concept premise, so it is a fact\<close>

concept_instance tc: wnest where w = "mz k0" (transparent) sorry
ML \<open>val start = \<^theory>\<close>
lemma (in wnest) nest_at [concept_intro, concept_export]: "0 < n \<Longrightarrow> nest (mz n)" sorry
ML \<open>
  val _ =
    check_added start "a rule of a concept, and a copy that is a fact" start \<^theory>
      (["wnest S \<Longrightarrow> 0 < n \<Longrightarrow> nest (mz n)", "concept (tr G) \<Longrightarrow> 0 < n \<Longrightarrow> nest (mz n)",
        "concept (tv G) \<Longrightarrow> 0 < n \<Longrightarrow> nest (mz n)", "0 < n \<Longrightarrow> nest (mz n)"] @
       parts "nest (mz n)" "0 < n" ("Fa n", "Fb n"));
  val start = \<^theory>;
\<close>

lemma Rl_pair [extract_concepts]: "group G \<Longrightarrow> Rl 0 (pair (Ga G) (Gb G))" sorry
ML \<open>
  val _ =
    check_added start "a relation handed over" start \<^theory>
      ["group G \<Longrightarrow> comm_group (mix (Ga G) (Gb G))"];
  val start = \<^theory>;
\<close>

text \<open>Nothing is activated on a variable of a theorem that is handed over: comm_group K0, an item of
  konst that is on no view of its structure, is stored from the relation on a constant alone\<close>

consts zT :: "int twin"

lemma Rl_konst [concept_extraction]: "Rl n T \<Longrightarrow> konst T" sorry
lemma Rl_any: "Rl 0 T" sorry
lemma Rl_zT: "Rl 0 zT" sorry
ML \<open>
  val start = \<^theory>;
  val _ = check_step start "a relation on a variable handed over" (handed "Rl_any") start [];
  val _ =
    check_step start "the same on a constant" (handed "Rl_zT") start ["konst zT", "comm_group K0"];
\<close>

lemma monoid_Ha [concept_intro]: "group G \<Longrightarrow> monoid (group.monoid (Ha G))" sorry
ML \<open>
  val _ =
    check_added start "a strengthened rule" start \<^theory>
      ["group G \<Longrightarrow> monoid (group.monoid (Ha G))", "group G \<Longrightarrow> concept (Ha G)"];
\<close>


ML \<open>S1.finish \<^theory>\<close>

end
