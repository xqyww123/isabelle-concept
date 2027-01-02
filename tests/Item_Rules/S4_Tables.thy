(*The table that completion gives, compared whole (32.1, 32.6 and 32.8 of
  CONCEPT_DESIGN_B_REASONING.md): a rule and the equations that complete it in each order and by
  merges, and after the rule is deleted; an entry that another rule keeps, whose completions come
  back with it; an entry that a parent has completed, left as it is at the beginning of a theory;
  a completion that was taken apart, handed over; an equation whose right side is an instance of
  the argument of its left side, met by an item rule; an entry that two declarations complete to
  one; and on the level of a block a rule deleted there, and a completion that the theory has.
  The theories are made in ML below this one*)
theory S4_Tables
  imports S4_World
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>
structure Tables =
struct

(*steps of a theory, on the facts of these names*)
fun declared text name thy = S1.declared text (Global_Theory.get_thm thy name) thy;
val intro = declared "concept_intro";
val delete = declared "concept_intro del";
val handed = declared "extract_concepts";
(*the equation of this name, declared as that of a concept, or as a rewrite of an instance*)
fun concept_eq name thy =
  S1.feed (Concept_Reasoner.Concept_Definition name) [Global_Theory.get_thm thy name] thy;
fun instance_eq name thy =
  S1.feed (Concept_Reasoner.Instance name) [Global_Theory.get_thm thy name] thy;
val limit = Config.put_global Concept_Reasoner.extraction_limit;

(*a theory of this name below these, made by the steps in their order*)
fun child name parents steps = S1.child name parents (fold I steps);

(*the entry of the theory with this proposition*)
fun entry thy s =
  let val p = Logic.varify_types_global (S1.prop (Proof_Context.init_global thy) s)
  in find_first (fn q => Pattern.equiv thy (p, q)) (Concept_Reasoner.theory_propositions thy) end;
fun check_entries out label thy =
  List.app (fn s => S1.pass out (is_some (entry thy s)) [label, "the theory has " ^ s]);

end;

open Tables;
\<close>


section \<open>A rule and the equations that complete it\<close>

text \<open>yg_eq completes a rule, and ym_eq what that gives.  Each case for a rule with a premise that
  is a concept fact, rc, and for one without, rq.  rc_ym and rq_ym are what yg_eq completes them
  to\<close>

consts yg :: "int group"  ym :: "int monoid"  ym2 :: "int monoid"

lemma rc: "cg S \<Longrightarrow> comm_monoid (group.monoid S)" sorry
lemma rc_ym: "cg yg \<Longrightarrow> comm_monoid ym" sorry
lemma rq: "Qg S \<Longrightarrow> comm_monoid (group.monoid S)" sorry
lemma rq_ym: "Qg yg \<Longrightarrow> comm_monoid ym" sorry
lemma yg_eq: "group.monoid yg = ym" sorry
lemma ym_eq: "ym = ym2" sorry

text \<open>In each order and by a merge.  With yg_eq alone the tables are equal.  With two equations in a
  chain the table depends on the order: of a rule declared after both the completion is at ym2
  only, that at ym is not made.  Every theory has the one at ym2.  After the deletion of the rule
  each theory has the table of the equations alone\<close>

ML \<open>
  val base = \<^theory>;

  (*the theory with these equations; those with the rule of this name too, by their orders*)
  fun theories label r equations =
    let
      val child = child o prefix ("S4_T_" ^ label ^ "_" ^ r ^ "_");
      val with_rule = child "Alone" [base] [intro r];
      val with_equations = child "Equations" [base] equations;
      val (first, others) = chop 1 equations;
    in
      (with_equations,
       [("the rule first", child "First" [base] (intro r :: equations)),
        ("the rule after the first equation", child "Second" [base] (first @ [intro r] @ others)),
        ("the rule last", child "Last" [base] (equations @ [intro r])),
        ("the rule's parent first", child "Merge" [with_rule, with_equations] []),
        ("the equations' parent first", child "Merge_Rev" [with_equations, with_rule] [])])
    end;
  fun check_deleted r (with_equations, made) =
    S4.check_tables base (r ^ " deleted: nothing of it is left")
      (("the equations alone", with_equations) :: map (apsnd (delete r)) made);
  fun check_orders r premise =
    let
      val one = theories "One" r [concept_eq "yg_eq"];
      val both = theories "Both" r [concept_eq "yg_eq", concept_eq "ym_eq"];
    in
      check_entries base (r ^ " and yg_eq") (#2 (hd (#2 one))) [premise ^ " \<Longrightarrow> comm_monoid ym"];
      S4.check_tables base (r ^ " and yg_eq") (#2 one);
      #2 both |> List.app (fn (order, thy) =>
        check_entries base (r ^ " and both equations, " ^ order) thy
          [premise ^ " \<Longrightarrow> comm_monoid ym2"]);
      check_deleted r one;
      check_deleted r both
    end;
  val _ = check_orders "rc" "cg yg";
  val _ = check_orders "rq" "Qg yg";
\<close>

text \<open>An entry that another rule keeps: rc_ym is the completion of rc, one entry with two sources.
  Where either is deleted the other keeps it, and its completion by ym_eq is there again\<close>

ML \<open>
  fun check_two r premise =
    let
      val equations = [concept_eq "yg_eq", concept_eq "ym_eq"];
      val other = r ^ "_ym";
      fun made name rules = child ("S4_T_" ^ name ^ "_" ^ r) [base] (map intro rules @ equations);
      val two = made "Two" [r, other];
    in
      check_entries base (r ^ " deleted, " ^ other ^ " keeps its entry") (delete r two)
        [premise ^ " \<Longrightarrow> comm_monoid ym", premise ^ " \<Longrightarrow> comm_monoid ym2"];
      S4.check_tables base (r ^ " deleted, " ^ other ^ " keeps its entry")
        [(other ^ " alone", made "Other" [other]), (r ^ " deleted", delete r two)];
      S4.check_tables base (other ^ " deleted, " ^ r ^ " keeps its entry")
        [(r ^ " alone", made "Rule" [r]), (other ^ " deleted", delete other two)];
      S4.check_tables base (r ^ " and " ^ other ^ " deleted")
        [("the equations alone", made "None" []),
         (r ^ " first", two |> delete r |> delete other),
         (other ^ " first", two |> delete other |> delete r)]
    end;
  val _ = check_two "rc" "cg yg";
  val _ = check_two "rq" "Qg yg";
\<close>


section \<open>A completion that is taken apart\<close>

text \<open>kf_r is handed over, and kf_eq completes it to a fact on group.sub (group.sub yg yH) yK.
  Taken apart, this gives group (group.sub yg yH) whatever the limit, and that gives group yg
  where the limit allows it.  At the beginning of a theory with the limit 0 a completion made
  there leaves the second step as stopped work; where a parent has completed kf_r, none is made.
  And what the completion gave, handed over, adds no entry\<close>

consts kf :: "nat \<Rightarrow> int group"  yn :: nat  yH :: "int set"  yK :: "int set"

lemma kf_r: "Qg n \<Longrightarrow> group (kf n)" sorry
lemma kf_eq: "kf yn = group.sub (group.sub yg yH) yK" sorry
lemma kf_yn: "Qg yn \<Longrightarrow> group (group.sub (group.sub yg yH) yK)" sorry

ML \<open>
  val base = \<^theory>;
  fun pieces thy = length (#pieces (Concept_Reasoner.stored_work thy));
  val second = "Qg yn \<Longrightarrow> group yg";
  val with_kf = child "S4_T_Fact" [base] [handed "kf_r"];
  val completed = child "S4_T_Fact_Completed" [with_kf] [instance_eq "kf_eq"];
  val low = child "S4_T_Low" [base] [limit 0];
  val low_eq = child "S4_T_Low_Equation" [base] [limit 0, instance_eq "kf_eq"];
  val _ = check_entries base "a fact completed" completed [second];
  val _ =
    [("the limit's parent first", "First", I), ("the limit's parent last", "Last", rev)]
    |> List.app (fn (order, name, arrange) =>
      let
        val done = child ("S4_T_Done_Low_" ^ name) (arrange [low, completed]) [];
        val control = child ("S4_T_Control_Low_" ^ name) (arrange [low_eq, with_kf]) [];
        fun at thy = string_of_int (Config.get_global thy Concept_Reasoner.extraction_limit);
      in
        S1.pass base (pieces done = pieces completed)
          ["a parent has completed the entry, " ^ order, "no work is stopped",
           "the limit " ^ at done, "pieces " ^ string_of_int (pieces done)];
        S1.pass base (pieces control > 0 andalso is_none (entry control second))
          ["the control, " ^ order, "the second step is stopped work",
           "the limit " ^ at control, "pieces " ^ string_of_int (pieces control)]
      end);
  val _ =
    let val added = length (Concept_Reasoner.theory_propositions (handed "kf_yn" completed)) -
      length (Concept_Reasoner.theory_propositions completed)
    in
      S1.pass base (added = 0)
        ["what the completion gave, handed over", "entries added: " ^ string_of_int added]
    end;
\<close>


section \<open>An equation that gives an instance of its own left side\<close>

text \<open>dfg is of the item of has_derived on FG k, and its right side is an instance of FG k.  hd, a
  rule with a condition, and hd_all, an entailment, lead from group (FG k) to has_derived (FG k),
  whose item dfg makes group (FG (Suc k)): the declarations end and the goals hold, whichever
  comes first, and whether the equation is that of a concept or of an instance.  Under Qg k, fgq
  leaves Qg (Suc k), so each goal there needs what the equation completes\<close>

consts FG :: "nat \<Rightarrow> 'a group" derived :: "'a group \<Rightarrow> 'a group" en :: "'a group \<Rightarrow> bool"

concept 'a has_derived = "'a group" + assumes dg: "group (derived \<S>)"

lemma hd: "group G \<Longrightarrow> en G \<Longrightarrow> has_derived G" sorry
lemma hd_all: "group G \<Longrightarrow> has_derived G" sorry
lemma fg: "group (FG k)" sorry
lemma fgq: "Qg k \<Longrightarrow> group (FG k)" sorry
lemma dfg: "derived (FG k) = FG (Suc k)" sorry

ML \<open>
  val base = \<^theory> |> limit 30;
  val goals =
    [("hd", "fg", ["group (FG (Suc k))", "has_derived (FG k) \<Longrightarrow> group (FG (Suc k))",
        "en (FG k :: int group) \<Longrightarrow> has_derived (FG k :: int group)",
        "en (FG (Suc k)) \<Longrightarrow> group (derived (FG (Suc k)))"]),
     ("hd_all", "fgq", ["Qg k \<Longrightarrow> group (FG (Suc k))", "Qg k \<Longrightarrow> has_derived (FG (Suc k))",
        "Qg k \<Longrightarrow> group (FG (Suc (Suc k)))"])];
  val _ =
    goals |> List.app (fn (rule, fact, ss) =>
      [("a concept's equation", concept_eq "dfg"), ("an instance's equation", instance_eq "dfg")]
      |> List.app (fn (kind, equation) =>
        [("first", [intro rule, intro fact, equation]),
         ("last", [intro fact, equation, intro rule])]
        |> List.app (fn (order, steps) =>
          let
            val ctxt = Proof_Context.init_global (fold I steps base);
            val name = rule ^ " " ^ order ^ ", " ^ kind;
          in
            List.app (fn s => S1.verdict base (name ^ ": " ^ s) (S1.proves ctxt s) true) ss
          end)));
\<close>


section \<open>An entry that two declarations complete to one\<close>

text \<open>uv has an occurrence of each of two equations.  In the form of the one step the other equation
  is used too, so that the two declarations give one entry, which has walked both\<close>

consts pr :: "int group \<Rightarrow> int group \<Rightarrow> int group"
  u1 :: "nat \<Rightarrow> int group"  u2 :: "nat \<Rightarrow> int group"
  v1 :: "nat \<Rightarrow> int group"  v2 :: "nat \<Rightarrow> int group"

lemma u_eq: "u1 (Suc n) = u2 n" sorry
lemma v_eq: "v1 (Suc n) = v2 n" sorry
lemma uv: "group (pr (u1 n) (v1 n))" sorry

ML \<open>
  val base = \<^theory>;
  val _ =
    [[intro "uv", concept_eq "u_eq", concept_eq "v_eq"],
     [concept_eq "v_eq", intro "uv", concept_eq "u_eq"],
     [concept_eq "u_eq", concept_eq "v_eq", intro "uv"]]
    |> List.app (fn steps =>
      let
        val thy = fold I steps base;
        val walked =
          S4.with_conclusion thy (Proof_Context.init_global thy) "group (pr (u2 ?n) (v2 ?n))"
            (Concept_Reasoner.theory_propositions thy)
          |> map (fn p =>
              (case Concept_Reasoner.entry_note thy p of
                SOME (SOME {walked, ...}, _) => sort_strings walked
              | _ => []));
      in
        S1.pass base (walked = [["concept u_eq", "concept v_eq"]])
          ["two declarations, one entry", "walked " ^ commas (map commas walked)]
      end);
\<close>


section \<open>On the level of a block\<close>

text \<open>What the theory has does not count for a fact that a block notes: the level has the entry
  too, and keeps it when the rule of the theory is deleted in the block, as a block opened after
  the deletion has it\<close>

ML \<open>
  (*whether entries_for finds an entry with this proposition on the level ctxt*)
  fun finds ctxt s =
    let val p = S1.prop ctxt s in
      Concept_Reasoner.entries_for ctxt (Logic.strip_imp_concl p)
      |> exists (fn {rule, ...} => Thm.prop_of rule aconv p)
    end;
  fun check_level ctxt label s expected =
    S1.pass (Proof_Context.theory_of ctxt) (finds ctxt s = expected)
      [label, s, "found: " ^ Value.print_bool (finds ctxt s)];
  val rule = "Qg yg \<Longrightarrow> comm_monoid ym";
\<close>

declare rq_ym [concept_intro]

context notes [[auto_concept_extraction]] notes noted = rq_ym
begin
ML \<open>check_level \<^context> "a rule of the theory, before its deletion" rule true\<close>
declare rq_ym [concept_intro del]
ML \<open>
  check_level \<^context> "a rule of the theory that the block notes, after its deletion" rule true
\<close>
end

context notes [[auto_concept_extraction]] notes noted = rq_ym
begin
ML \<open>check_level \<^context> "a rule of the theory, a block opened after its deletion" rule true\<close>
end

text \<open>So with a completion of the theory: rq_ym is what yg_eq completes rq to\<close>

declare rq [concept_intro]
setup \<open>concept_eq "yg_eq"\<close>

context notes [[auto_concept_extraction]] notes noted = rq_ym
begin
ML \<open>
  val {entries, ...} = Concept_Reasoner.contextual_contents \<^context>;
  val _ =
    S1.pass \<^theory>
      (is_some (entry \<^theory> rule) andalso member (op aconv) entries (S1.prop \<^context> rule))
      ["a completion that the theory has", rule, "the level has the entry too"];
\<close>
end

ML \<open>S1.finish \<^theory>\<close>

end
