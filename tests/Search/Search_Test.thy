(*the search of concept_fact on the intro table, on the type layer without record extension:
  Concept_Search.search, search_unconditional, has_applicable_rule and the limits of the
  options.  The second part of the old Search_Test, with every expectation derived anew from
  the search plan*)
theory Search_Test
  imports Search_Tidy_Test
begin

ML_file "../thread_messages.ML"

text \<open>The tests state their facts in contexts and rely on the facts being taken as they come.\<close>

declare [[auto_concept_extraction]]

concept 'a mon = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
    and unit: "one \<in> carrier"
concept 'a grp = "'a mon" + inv :: "'a \<Rightarrow> 'a"
  + assumes inv_closed: "x \<in> carrier \<Longrightarrow> inv x \<in> carrier"
concept 'a cgrp = "'a grp"
  + assumes comm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"

ML \<open>
structure S =
struct
  open S;

  fun goal ctxt s =
    Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s;

  (*a name without its theory or "local" in front*)
  fun short thy name =
    (case Long_Name.explode name of
      q :: (rest as _ :: _) =>
        if q = "local" orelse
          exists (fn thy' => Context.theory_base_name thy' = q) (thy :: Theory.ancestors_of thy)
        then Long_Name.implode rest
        else name
    | _ => name);

  (*the name of the rule of an entry: that of a fact of the context, or of the fact of the
    theories of the tests that states the same; an entry that no fact states is shown by its
    rule*)
  fun entry_name ctxt ({rule, ...}: I.entry) =
    let
      val thy = Proof_Context.theory_of ctxt;
      val before_tests =
        Global_Theory.facts_of (Context.get_theory {long = false} thy "Search_Tidy_Test");
      fun states (_, [th]) = Pattern.equiv thy (Thm.prop_of th, Thm.prop_of rule)
        | states _ = false;
    in
      if Thm.has_name_hint rule then short thy (Thm_Name.print (Thm.get_name_hint rule))
      else
        (case
          find_first states (Facts.dest_static false [before_tests] (Global_Theory.facts_of thy))
        of
          SOME (name, _) => short thy name
        | NONE => "{" ^ show ctxt (Thm.prop_of rule) ^ "}")
    end;

  (*a derivation: each goal with the rules of its solutions, each rule with its premises.  A
    solution of no entry: the step to the goal of the form, which has that goal as its
    premise, or a fact proved in the call, which has no premise*)
  fun derivation ctxt ({top, goals}: I.derivation) =
    let
      fun show_goal n =
        let val {goal, solutions} = the (Inttab.lookup goals n) in
          show ctxt goal ^ " by " ^
          space_implode " | " (solutions |> map (fn I.Solution {entry, premises, ...} =>
            (case entry of
              SOME entry' => entry_name ctxt entry'
            | NONE => if null premises then "proved in the call" else "form") ^
            (if null premises then "" else " [" ^ commas (map premise premises) ^ "]")))
        end
      and premise (I.Concept {params, hyps, goal}) =
            (if null params then "" else "!!" ^ implode_space (map (#1 o #2) params) ^ ". ") ^
            implode (map (fn h as {hyp, simp} =>
              show ctxt hyp ^
              (if is_some simp then " = " ^ show ctxt (I.shown_hypothesis h) else "") ^
              " ==> ") hyps) ^ "(" ^ show_goal goal ^ ")"
        | premise (I.Remaining {cond, simp, closed}) =
            "cond " ^ show ctxt cond ^
            (case (closed, simp) of
              (SOME _, _) => " = True"
            | (NONE, SOME eq) =>
                " = " ^ show ctxt (#2 (Logic.dest_equals (Thm.prop_of (Lazy.force eq))))
            | (NONE, NONE) => "");
    in show_goal top end;

  fun result ctxt r =
    (case r of
      I.Found {value, cut_short} =>
        "found" ^ (if cut_short then ", cut short" else "") ^ ": " ^
        derivation ctxt (#derivation value) ^
        "; conditions [" ^ commas (tidied_found' true ctxt value) ^ "]"
    | I.Failed I.No_Plan => "no plan"
    | I.Failed I.Stopped => "stopped"
    | I.Failed I.Not_Concept_Goal => "not a concept goal");

  val options = {max_distance = NONE, closing = Concept_Search.no_closing};
  fun search ctxt max_distance s =
    \<^try>\<open>
      result ctxt
        (Concept_Search.search {max_distance = max_distance, closing = Concept_Search.no_closing}
          ctxt (goal ctxt s))
      catch exn => "EXCEPTION " ^ Runtime.exn_message exn\<close>;
  (*the result with the number of the goals that the call has told*)
  fun counted ctxt s =
    let val (r, {goals, ...}) = Concept_Search.search_with_counts options ctxt (goal ctxt s)
    in string_of_int goals ^ " goals, " ^ result ctxt r end;

  (*the result of f with what it traces, or with what it warns of, in this thread*)
  val captured = Thread_Messages.tracing;
  val warned = Thread_Messages.warnings;

  (*what f traces in this thread*)
  fun traced f = #2 (captured f);

  (*what the searches that f starts in the context trace of goals and their forms: "W ~> F"
    for a goal W that is also tried in its form F; each line once.  The line that a search
    without a plan begins with is no line of a form*)
  fun forms ctxt f =
    let
      val goal = "concept_fact: the goal \"";
      fun between a b line =
        (case first_field a line of
          SOME (w, rest) => Option.map (fn (g, _) => (w, g)) (first_field b rest)
        | NONE => NONE);
      fun shown line =
        if not (String.isPrefix goal line) orelse
          is_some (first_field "\" has no solution" line)
        then NONE
        else
          let val line' = unprefix goal line in
            (case between "\" is also tried in its simplified form \"" "\"" line' of
              SOME (w, form) => SOME (w ^ " ~> " ^ form)
            | NONE => SOME ("UNKNOWN LINE " ^ line'))
          end;
    in
      traced (fn () => ignore (f (Config.put Concept_Type.trace true ctxt)))
      |> map_filter shown |> distinct (op =) |> space_implode "; "
    end;

  (*an instance q.n of a concept at 'a with the parameters G, of the given type, and H, a set,
    under the premises: a member of the family q.  The type layer alone defines it, so it has
    no rule of its own in the intro table*)
  fun member (q, n) concept GT wh prems thy =
    let
      val a = TFree ("'a", \<^sort>\<open>type\<close>);
      val ctxt = Proof_Context.init_global thy |> Variable.declare_typ a;
      val GT = Syntax.read_typ ctxt GT and HT = HOLogic.mk_setT a;
      val ([g, h], ctxt) =
        Proof_Context.add_fixes
          [(Binding.name "G", SOME GT, NoSyn), (Binding.name "H", SOME HT, NoSyn)] ctxt;
      fun path s = map (rpair Position.none) (space_explode "." s);
    in
      Concept_Type.define_instance ctxt
        {family = SOME q, name = Binding.qualify true q (Binding.name n), define = true,
         concept = ([a], concept), params = [Free (g, GT), Free (h, HT)],
         where_ = map (pair true o apfst path) wh,
         premises = map (Syntax.read_term ctxt) prems, conditions = NONE} thy
      |> (fn {define, ...} => define [] thy) |> snd
    end;
end
\<close>


section \<open>The search\<close>

axiomatization center :: "'a grp \<Rightarrow> 'a grp"
    and sub :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and central :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
    and cyclic :: "'a set \<Rightarrow> bool"
    and prod :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
    and gprod :: "nat set \<Rightarrow> (nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
    and app :: "('a grp \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
    and quo :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and dir :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and wk :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and sc :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and dip :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and away :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and gprod2 :: "nat set \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
    and twin :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and gprod3 :: "nat set \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
    and ov :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and twin2 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
  where center_comm: "grp G \<Longrightarrow> cgrp (center G)"
    and sub_grp: "grp G \<Longrightarrow> H \<subseteq> mon.carrier (grp.mon G) \<Longrightarrow> grp (sub G H)"
    and sub_central: "grp G \<Longrightarrow> central G H \<Longrightarrow> cgrp (sub G H)"
    and sub_cyclic: "grp (sub G H) \<Longrightarrow> cyclic H \<Longrightarrow> cgrp (sub G H)"
    and prod_grp: "(\<And>i. grp (F i)) \<Longrightarrow> grp (prod F)"
    and prod_cgrp: "(\<And>i. cgrp (F i)) \<Longrightarrow> cgrp (prod F)"
    and gprod_grp: "(\<And>i. i \<in> I \<Longrightarrow> grp (F i)) \<Longrightarrow> grp (gprod I F)"
    and app_grp: "(\<And>X. grp X \<Longrightarrow> grp (f X)) \<Longrightarrow> grp (app f)"
    and quo_central: "grp G \<Longrightarrow> central G H \<Longrightarrow> cgrp (quo G H)"
    and quo_cyclic: "grp G \<Longrightarrow> cyclic H \<Longrightarrow> cgrp (quo G H)"
    and dir_cyclic: "cyclic H \<Longrightarrow> cgrp (dir G H)"
    and dir_central: "grp G \<Longrightarrow> central G H \<Longrightarrow> cgrp (dir G H)"
    and wk_grp: "cgrp (wk G H) \<Longrightarrow> grp (wk G H)"
    and wk_cgrp: "central G H \<Longrightarrow> cgrp (wk G H)"
    and sc_cgrp: "central G H \<Longrightarrow> cgrp (sc G H)"
    and dip_cyclic: "cyclic H \<Longrightarrow> cgrp (dip G H)"
    and dip_away: "grp (away G H) \<Longrightarrow> central G H \<Longrightarrow> cgrp (dip G H)"
    and away_sub: "grp (sub G H) \<Longrightarrow> grp (away G H)"
    and gprod2_grp:
      "(\<And>i. i \<in> I \<Longrightarrow> (\<And>j. j \<in> J \<Longrightarrow> grp (E i j))) \<Longrightarrow> grp (gprod2 I J E)"
    and twin_grp:
      "(central G H \<Longrightarrow> grp (sub G H)) \<Longrightarrow> (central G H \<Longrightarrow> cyclic H \<Longrightarrow> grp (sub G H)) \<Longrightarrow>
        grp (twin G H)"
    and ov_grp: "grp (sub G H) \<Longrightarrow> cyclic H \<Longrightarrow> grp (ov G H)"
    and twin2_grp:
      "(central G H \<Longrightarrow> grp (sub G H)) \<Longrightarrow> (central G H \<Longrightarrow> grp (ov G H)) \<Longrightarrow> grp (twin2 G H)"

declare center_comm [concept_intro]
declare sub_grp [concept_intro!]
declare sub_central [concept_intro] and sub_cyclic [concept_intro]
declare prod_grp [concept_intro] and prod_cgrp [concept_intro]
declare gprod_grp [concept_intro] and app_grp [concept_intro]
declare quo_central [concept_intro] and quo_cyclic [concept_intro]
declare dir_central [concept_intro] and dir_cyclic [concept_intro]
declare wk_grp [concept_intro] and wk_cgrp [concept_intro!] and sc_cgrp [concept_intro!]
declare dip_cyclic [concept_intro] and dip_away [concept_intro] and away_sub [concept_intro]
declare gprod2_grp [concept_intro] and twin_grp [concept_intro]
declare ov_grp [concept_intro!] and twin2_grp [concept_intro]

text \<open>A rule whose premise has a !! behind a ==>.  A fact of a theory never has: it is put
  into the form with every !! in front (gprod2_grp above is).  So this rule is made in ML.\<close>

setup \<open>fn thy =>
  let
    val prop =
      Syntax.read_prop_global thy
        "(\<And>i. i \<in> I \<Longrightarrow> (\<And>j. j \<in> J \<Longrightarrow> grp (E i j))) \<Longrightarrow> grp (gprod3 I J E)";
    val (th, thy') =
      Global_Theory.store_thm
        (Binding.name "gprod3_grp", Skip_Proof.make_thm thy (Logic.varify_global prop)) thy;
    val _ =
      (case Thm.prems_of th of
        [\<^Const_>\<open>Pure.all _ for \<open>Abs (_, _, \<^Const_>\<open>Pure.imp for _ \<^Const_>\<open>Pure.all _ for _\<close>\<close>)\<close>\<close>] => ()
      | _ => error "The premise of gprod3_grp has no !! behind a ==>");
    val concept_intro =
      Attrib.attribute_cmd (Proof_Context.init_global thy')
        (Token.make_src ("concept_intro", Position.none) []);
  in Context.theory_map (#2 o Thm.apply_attribute concept_intro th) thy' end\<close>

lemma
  fixes G G' :: "'a grp" and H :: "'a set" and K :: "nat \<Rightarrow> 'a set" and J :: "nat set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val search = S.search ctxt;
    val tie =
      "found: cgrp (sub G H) by sub_central [cond central G H] | sub_cyclic " ^
      "[(grp (sub G H) by sub_grp [cond H \<subseteq> mon.carrier (grp.mon G)]), " ^
      "cond cyclic H]; " ^
      "conditions [central G H \<or> H \<subseteq> mon.carrier (grp.mon G) \<and> cyclic H]";
    val _ = S.expect
     [("a rule and a fact of the context",
        "found: cgrp (center G) by center_comm; conditions []",
        search NONE "cgrp (center G)"),
      (*the view of the major parent is a rule of the system under the key of the view: it
        adds no distance, and its premise keeps the distance*)
      ("a fact through the view of the major parent",
        "found: mon (grp.mon G) by grp.mon; conditions []",
        search (SOME 0) "mon (grp.mon G)"),
      ("a rule on the premise of a rule",
        "found: cgrp (center (center G)) by center_comm [(grp (center G) by center_comm" ^
          ")]; conditions []",
        search NONE "cgrp (center (center G))"),
      ("nothing closes the premise", "no plan", search NONE "cgrp (center G')"),
      ("no rule", "no plan", search NONE "cgrp G"),
      ("not a concept goal", "not a concept goal",
        search NONE "H \<subseteq> mon.carrier (grp.mon G)"),
      (*a safe rule of the concept of the goal leaves its condition at the distance 0*)
      ("a safe rule with a condition",
        "found: grp (sub G H) by sub_grp [cond H \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [H \<subseteq> mon.carrier (grp.mon G)]",
        search (SOME 0) "grp (sub G H)"),
      (*the same rule behind the view of the major parent: as near as on the goal of its own
        concept (with record extension it was one concept below, at the distance 1)*)
      ("a safe rule behind the view of the major parent, within 0",
        "found: mon (grp.mon (sub G H)) by grp.mon [(grp (sub G H) by sub_grp [" ^
          "cond H \<subseteq> mon.carrier (grp.mon G)])]; " ^
          "conditions [H \<subseteq> mon.carrier (grp.mon G)]",
        search (SOME 0) "mon (grp.mon (sub G H))"),
      (*a safe rule one concept below the goal, in the block of one type: distance 1*)
      ("a safe rule one concept below, within 0", "no plan", search (SOME 0) "grp (sc G H)"),
      ("a safe rule one concept below, within 1",
        "found: grp (sc G H) by sc_cgrp [cond central G H]; conditions [central G H]",
        search (SOME 1) "grp (sc G H)"),
      (*two unsafe rules tie at 1.  The premise grp (sub G H) of sub_cyclic speaks of the
        structure of the goal at a concept that the goal gives: it stays at the distance 0,
        where sub_grp leaves its condition for nothing; else sub_cyclic would come to 2.  The
        conditions stand in the order of the premises that leave them*)
      ("two unsafe rules, within 0", "no plan", search (SOME 0) "cgrp (sub G H)"),
      ("two unsafe rules tie", tie, search NONE "cgrp (sub G H)"),
      (*the premise cgrp (wk G H) of wk_grp speaks of the structure of the goal, but at a
        concept that the goal does not give: it is one leap away, and so is the condition that
        the safe rule wk_cgrp leaves there; wk_cgrp on the goal itself is one concept below.
        Within 1 both solutions are found, and they tie; the one by wk_grp asks for the same
        condition through its goal, so it says no more than the other: it enters without the
        result being evaluated again, and is left out of what the search gives*)
      ("a premise on the structure of the goal at a stronger concept, within 0", "no plan",
        search (SOME 0) "grp (wk G H)"),
      ("a premise on the structure of the goal at a stronger concept, within 1",
        "found: grp (wk G H) by wk_cgrp [cond central G H]; conditions [central G H]",
        search (SOME 1) "grp (wk G H)"),
      (*the goal of a premise under !! has a new free variable for the parameter*)
      ("a premise under !!",
        "found: grp (Search_Test.prod (\<lambda>i. sub G (K i))) by prod_grp [!!i_. (grp (sub G (K i_)) " ^
          "by sub_grp [cond K i_ \<subseteq> mon.carrier (grp.mon G)])]; " ^
          "conditions [\<And>i. K i \<subseteq> mon.carrier (grp.mon G)]",
        search NONE "grp (prod (\<lambda>i. sub G (K i)))"),
      ("a premise under !! and ==>",
        "found: grp (gprod J (\<lambda>i. sub G (K i))) by gprod_grp [!!i_. i_ \<in> J ==> " ^
          "(grp (sub G (K i_)) by sub_grp [cond K i_ \<subseteq> mon.carrier (grp.mon G)])]; " ^
          "conditions [\<And>i. i \<in> J \<Longrightarrow> K i \<subseteq> mon.carrier (grp.mon G)]",
        search NONE "grp (gprod J (\<lambda>i. sub G (K i)))"),
      (*the goal under !! is one leap from the top: there sub_cyclic comes to 3 and sub_central
        to 2; the two rules of quo tie at every distance*)
      ("one rule under !!",
        "found: cgrp (Search_Test.prod (\<lambda>i. sub G (K i))) by prod_cgrp [!!i_. " ^
          "(cgrp (sub G (K i_)) by sub_central [cond central G (K i_)])]; " ^
          "conditions [\<And>i. central G (K i)]",
        search NONE "cgrp (prod (\<lambda>i. sub G (K i)))"),
      ("alternatives under !!",
        "found: cgrp (Search_Test.prod (\<lambda>i. quo G (K i))) by prod_cgrp [!!i_. " ^
          "(cgrp (quo G (K i_)) by quo_cyclic [cond cyclic (K i_)] | quo_central " ^
          "[cond central G (K i_)])]; " ^
          "conditions [\<And>i. cyclic (K i) \<or> central G (K i)]",
        search NONE "cgrp (prod (\<lambda>i. quo G (K i)))"),
      (*the name of a parameter is new: i is a variable of the goal*)
      ("a parameter of a name that the goal has",
        "found: grp (Search_Test.prod (\<lambda>j. sub G (K (j + i)))) by prod_grp [!!ia_. " ^
          "(grp (sub G (K (ia_ + i))) by sub_grp [" ^
          "cond K (ia_ + i) \<subseteq> mon.carrier (grp.mon G)])]; " ^
          "conditions [\<And>ia. K (ia + i) \<subseteq> mon.carrier (grp.mon G)]",
        search NONE "grp (prod (\<lambda>j. sub G (K (j + i))))"),
      (*the parameters and the hypotheses in their order; in the rule of gprod3 the second !!
        stands behind the first ==>*)
      ("a !! behind a ==>",
        "found: grp (gprod3 J J (\<lambda>i j. sub G (K (i + j)))) by gprod3_grp [!!i_ j_. i_ \<in> J ==> " ^
          "j_ \<in> J ==> (grp (sub G (K (i_ + j_))) by sub_grp [" ^
          "cond K (i_ + j_) \<subseteq> mon.carrier (grp.mon G)])]; " ^
          "conditions [\<And>i j. \<lbrakk>i \<in> J; j \<in> J\<rbrakk> \<Longrightarrow> K (i + j) \<subseteq> mon.carrier (grp.mon G)]",
        search NONE "grp (gprod3 J J (\<lambda>i j. sub G (K (i + j))))"),
      ("two parameters and two hypotheses",
        "found: grp (gprod2 J J (\<lambda>i j. sub G (K (i + j)))) by gprod2_grp [!!i_ j_. i_ \<in> J ==> " ^
          "j_ \<in> J ==> (grp (sub G (K (i_ + j_))) by sub_grp [" ^
          "cond K (i_ + j_) \<subseteq> mon.carrier (grp.mon G)])]; " ^
          "conditions [\<And>i j. \<lbrakk>i \<in> J; j \<in> J\<rbrakk> \<Longrightarrow> K (i + j) \<subseteq> mon.carrier (grp.mon G)]",
        search NONE "grp (gprod2 J J (\<lambda>i j. sub G (K (i + j))))"),
      (*the names of the parameters of one search differ: a goal under a !! under a !!.  The
        premise of prod_cgrp, which also applies to both goals, takes the names ia and ic*)
      ("a parameter under a parameter",
        "found: grp (Search_Test.prod (\<lambda>a. Search_Test.prod (\<lambda>b. sub G (K (a + b))))) by " ^
          "prod_grp [!!i_. (grp (Search_Test.prod (\<lambda>b. sub G (K (i_ + b)))) by prod_grp [!!ib_. " ^
          "(grp (sub G (K (i_ + ib_))) by sub_grp [" ^
          "cond K (i_ + ib_) \<subseteq> mon.carrier (grp.mon G)])])]; " ^
          "conditions [\<And>i ia. K (i + ia) \<subseteq> mon.carrier (grp.mon G)]",
        search NONE "grp (prod (\<lambda>a. prod (\<lambda>b. sub G (K (a + b)))))"),
      (*two premises on one fact under hypotheses that differ: each with its own*)
      ("hypotheses and no parameters",
        "found: grp (twin G H) by twin_grp [central G H ==> (grp (sub G H) by sub_grp " ^
          "[cond H \<subseteq> mon.carrier (grp.mon G)]), central G H ==> cyclic H ==> " ^
          "(grp (sub G H) by sub_grp [cond H \<subseteq> mon.carrier (grp.mon G)])]; " ^
          "conditions [central G H \<Longrightarrow> H \<subseteq> mon.carrier (grp.mon G), " ^
          "\<lbrakk>central G H; cyclic H\<rbrakk> \<Longrightarrow> H \<subseteq> mon.carrier (grp.mon G)]",
        search NONE "grp (twin G H)"),
      (*what two premises leave under the same hypothesis: each condition once*)
      ("two premises under one hypothesis that leave one condition both",
        "found: grp (twin2 G H) by twin2_grp [central G H ==> (grp (sub G H) by sub_grp " ^
          "[cond H \<subseteq> mon.carrier (grp.mon G)]), central G H ==> " ^
          "(grp (ov G H) by ov_grp [(grp (sub G H) by sub_grp [" ^
          "cond H \<subseteq> mon.carrier (grp.mon G)]), cond cyclic H])]; " ^
          "conditions [central G H \<Longrightarrow> H \<subseteq> mon.carrier (grp.mon G), " ^
          "central G H \<Longrightarrow> cyclic H]",
        search NONE "grp (twin2 G H)"),
      (*a hypothesis that concludes a concept fact: the premise is left to the user*)
      ("a premise that assumes a concept fact",
        "found: grp (app (\<lambda>X. sub X H)) by app_grp [cond \<And>X. grp X \<Longrightarrow> grp (sub X H)]; " ^
          "conditions [\<And>X. grp X \<Longrightarrow> grp (sub X H)]",
        search NONE "grp (app (\<lambda>X. sub X H))")];
  \<close>

  text \<open>Without conditions only; whether a rule applies.\<close>
  ML_val \<open>
    val ctxt = \<^context>;
    fun unconditional s =
      (case Concept_Search.search_unconditional Concept_Search.no_closing ctxt (S.goal ctxt s) of
        SOME d => S.derivation ctxt (#derivation d)
      | NONE => "none");
    val applies = Concept_Search.has_applicable_rule ctxt [] o S.goal ctxt;
    val _ = S.expect
     [("without conditions", "cgrp (center G) by center_comm",
        unconditional "cgrp (center G)"),
      ("only with a condition", "none", unconditional "grp (sub G H)"),
      ("not a concept goal", "none", unconditional "H \<subseteq> mon.carrier (grp.mon G)")];
    val _ = @{assert} (applies "cgrp (center G)");
    (*a rule applies though nothing closes its premise*)
    val _ = @{assert} (applies "cgrp (center G')");
    val _ = @{assert} (not (applies "cgrp G"));
    val _ = @{assert} (not (applies "H \<subseteq> mon.carrier (grp.mon G)"));
  \<close>

  text \<open>The limits that the options set.\<close>
  ML_val \<open>
    val ctxt = \<^context>;
    fun limited option n s = S.search (Config.put option n ctxt) NONE s;
    val tie =
      "found: cgrp (sub G H) by sub_central [cond central G H] | sub_cyclic " ^
      "[(grp (sub G H) by sub_grp [cond H \<subseteq> mon.carrier (grp.mon G)]), " ^
      "cond cyclic H]; " ^
      "conditions [central G H \<or> H \<subseteq> mon.carrier (grp.mon G) \<and> cyclic H]";
    val _ = S.expect
     [(*concept_fact_goal_limit counts the goals that the call tells; the one that it refuses
        stops the search.  Here they are the top goal and grp (center G); the premise grp G of
        center_comm, which g gives, is discharged at the match and is no goal*)
      ("the limit on goals not reached",
        "found: cgrp (center (center G)) by center_comm [(grp (center G) by center_comm)]; " ^
          "conditions []",
        limited Concept_Search.goal_limit 2 "cgrp (center (center G))"),
      ("stopped before a solution", "stopped",
        limited Concept_Search.goal_limit 1 "cgrp (center (center G))"),
      ("stopped at the top goal", "stopped",
        limited Concept_Search.goal_limit 0 "cgrp (center (center G))"),
      (*dir_cyclic solves the top goal at once, with a condition; dir_central needs
        grp (center G), one goal more.  The condition of dir_cyclic is tried at the Done of the
        top goal and stays open: that branch is then dearer and comes back after the branch of
        dir_central, whose goal the limit refuses before any solution*)
      ("the limit before the first solution",
        "stopped",
        limited Concept_Search.goal_limit 1 "cgrp (dir (center G) H)"),
      ("the limit not reached there",
        "found: cgrp (dir (center G) H) by dir_cyclic [cond cyclic H] | dir_central [" ^
          "(grp (center G) by center_comm), cond central (center G) H]; " ^
          "conditions [cyclic H \<or> central (center G) H]",
        limited Concept_Search.goal_limit 2 "cgrp (dir (center G) H)"),
      (*dip_cyclic solves the top goal at once, with a condition that stays open where it is
        tried, at the Done of the top goal: the branch of dip_away comes first then, and tells
        two goals more before it ends without a solution*)
      ("stopped one goal later",
        "stopped",
        limited Concept_Search.goal_limit 2 "cgrp (dip G H)"),
      ("the limit not reached by three goals",
        "found: cgrp (dip G H) by dip_cyclic [cond cyclic H]; conditions [cyclic H]",
        limited Concept_Search.goal_limit 3 "cgrp (dip G H)"),
      (*the option is the least effective distance that is not allowed*)
      ("no solution of the distance 1", "no plan",
        limited Concept_Search.max_leaps 1 "cgrp (sub G H)"),
      ("solutions of the distance 1", tie, limited Concept_Search.max_leaps 2 "cgrp (sub G H)"),
      ("one solution in the result",
        "found: cgrp (sub G H) by sub_central [cond central G H]; " ^
          "conditions [central G H]",
        limited Concept_Search.max_solution_number 1 "cgrp (sub G H)"),
      (*no rule with goals among its premises on a goal whose distance and number of rules come
        to the option: at 0, center_comm on the top goal*)
      ("depth 0", "no plan",
        limited Concept_Search.max_search_distance 0 "cgrp (center (sub G H))"),
      (*the premise grp (sub G H) of center_comm comes to the option 1 after one rule; there
        sub_grp leaves no goal, since its premise grp G is discharged at the match, so it is
        applied*)
      ("depth 1",
        "found: cgrp (center (sub G H)) by center_comm [(grp (sub G H) by sub_grp " ^
          "[cond H \<subseteq> mon.carrier (grp.mon G)])]; " ^
          "conditions [H \<subseteq> mon.carrier (grp.mon G)]",
        limited Concept_Search.max_search_distance 1 "cgrp (center (sub G H))")];
    (*with the trace: the nearest branch that the limit of distance cut, the ties at distance 1;
      without it, nothing*)
    val traced_lines =
      S.traced (fn () =>
        S.search (Config.put Concept_Type.trace true (Config.put Concept_Search.max_leaps 1 ctxt))
          NONE "cgrp (sub G H)");
    val expected_line =
      "concept_fact: the goal \"cgrp (sub G H)\" has no solution up to distance 0. " ^
      "The nearest branch cut by this limit is at distance 1 " ^
      "(please try \"concept_fact distance: 1\")";
    val _ =
      if member (op =) traced_lines expected_line then ()
      else error (cat_lines ("Traced:" :: traced_lines));
    val _ =
      \<^assert> (null (S.traced (fn () => limited Concept_Search.max_leaps 1 "cgrp (sub G H)")));
  \<close>
  show ?thesis ..
qed

text \<open>A fact of a refinement: on its own structure it gives the concepts above it in the block
  of its type, the view of the major parent of the owner of the type, and the predicate of all
  concepts.\<close>

lemma
  fixes C :: "'a grp"
  assumes c [concept_intro]: "cgrp C"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val search = S.search ctxt;
    val _ = S.expect
     [("a fact through an entailment", "found: grp C by c; conditions []",
        search NONE "grp C"),
      ("a fact through an entailment and the view of the major parent",
        "found: mon (grp.mon C) by grp.mon; conditions []",
        search NONE "mon (grp.mon C)"),
      ("the predicate of all concepts", "found: concept C by c; conditions []",
        search NONE "concept C")];
  \<close>
  show ?thesis ..
qed

text \<open>A parameter does not take the name of a variable of the context: else the fact on i would
  close the goal under the parameter.  Its name is internal (4.14 of the cache plan), and the
  condition shows the parameter by its own name.\<close>

lemma
  fixes G :: "'a grp" and K :: "nat \<Rightarrow> 'a set" and i :: nat
  assumes g [concept_intro]: "grp G" and s [concept_intro]: "grp (sub G (K i))"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("a parameter of a name that the context has",
        "found: grp (Search_Test.prod (\<lambda>a. sub G (K a))) by prod_grp [!!i_. (grp (sub G (K i_)) " ^
          "by sub_grp [cond K i_ \<subseteq> mon.carrier (grp.mon G)])]; " ^
          "conditions [\<And>i. K i \<subseteq> mon.carrier (grp.mon G)]",
        S.search ctxt NONE "grp (prod (\<lambda>a. sub G (K a)))"),
      ("the fact of the context still closes its own goal",
        "found: grp (sub G (K i)) by s; conditions []",
        S.search ctxt NONE "grp (sub G (K i))")];
  \<close>
  show ?thesis ..
qed


section \<open>Instances\<close>

text \<open>Three families over G and H, each with a member declared as mon and one declared as grp;
  the type layer alone defines them.  pam: without premises.  fam: both members under the
  premise that H is in the carrier.  gam: the member declared as grp has one premise more.\<close>

setup \<open>fn thy =>
  let
    fun family name mon_prems grp_prems =
      S.member (name, "mon") \<^type_name>\<open>mon\<close> "'a mon"
        [("carrier", "H"), ("mult", "mon.mult G"), ("one", "mon.one G")] mon_prems #>
      S.member (name, "grp") \<^type_name>\<open>grp\<close> "'a grp" [("inv", "grp.inv G")] grp_prems;
  in
    thy
    |> family "pam" [] []
    |> family "fam" ["H \<subseteq> mon.carrier G"] ["H \<subseteq> mon.carrier (grp.mon G)"]
    |> family "gam" ["H \<subseteq> mon.carrier G"] ["H \<subseteq> mon.carrier (grp.mon G)", "finite H"]
  end\<close>

axiomatization mid :: "'a grp \<Rightarrow> 'a grp"
    and pick :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and tw :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp"
  where mid_at: "x \<in> mon.carrier (grp.mon G) \<Longrightarrow> grp G \<Longrightarrow> cgrp (mid G)"
    and pick_at: "a \<in> mon.carrier (grp.mon G) \<Longrightarrow> a \<in> H \<Longrightarrow> grp G \<Longrightarrow> cgrp (pick G H a)"
    and tw_one: "a \<in> mon.carrier (grp.mon G) \<Longrightarrow> grp G \<Longrightarrow> cgrp (tw G H a)"
    and tw_two: "a \<in> H \<Longrightarrow> cyclic H \<Longrightarrow> grp G \<Longrightarrow> cgrp (tw G H a)"
    and pam_grp: "grp G \<Longrightarrow> grp (pam.grp G H)"
    and fam_grp: "H \<subseteq> mon.carrier (grp.mon G) \<Longrightarrow> grp G \<Longrightarrow> grp (fam.grp G H)"
    and gam_mon: "H \<subseteq> mon.carrier M \<Longrightarrow> mon M \<Longrightarrow> mon (gam.mon M H)"

declare mid_at [concept_intro!] and pick_at [concept_intro!]
declare pam_grp [concept_intro!, extract_concepts] and fam_grp [concept_intro!, extract_concepts]
  and gam_mon [concept_intro!]
declare tw_one [concept_intro] and tw_two [concept_intro]

lemma
  fixes G :: "'a grp" and H :: "'a set" and a :: 'a
  assumes g [concept_intro]: "grp G" and c [concept_intro]: "concept (gam.grp G H)"
    and c' [concept_intro]: "concept (gam.mon (grp.mon G) H)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val search = S.search ctxt;
    val _ = S.expect
     [(*the condition of mid_at is given to the user as the selector Simpset makes it; its
        variable stays*)
      ("a condition that the selector Simpset rewrites",
        "found: cgrp (mid (pam.grp G H)) by mid_at " ^
          "[cond ?x \<in> mon.carrier (grp.mon (pam.grp G H)) = ?x \<in> H, " ^
          "(grp (pam.grp G H) by pam_grp)]; conditions [?x \<in> H]",
        search NONE "cgrp (mid (pam.grp G H))"),
      (*two conditions that are the same once the selector Simpset has rewritten one: one for
        the user*)
      ("conditions that are the same as they are given to the user",
        "found: cgrp (pick (pam.grp G H) H a) by pick_at " ^
          "[cond a \<in> mon.carrier (grp.mon (pam.grp G H)) = a \<in> H, cond a \<in> H, " ^
          "(grp (pam.grp G H) by pam_grp)]; conditions [a \<in> H]",
        search NONE "cgrp (pick (pam.grp G H) H a)"),
      (*two rules tie.  The condition of tw_one is, as the selector Simpset makes it, one of
        the two conditions of tw_two: the solution of tw_two asks more, and the user is given
        that of tw_one alone*)
      ("a condition that the selector Simpset rewrites is compared as it is given to the user",
        "found: cgrp (tw (pam.grp G H) H a) by tw_two [cond a \<in> H, cond cyclic H, " ^
          "(grp (pam.grp G H) by pam_grp)] | tw_one " ^
          "[cond a \<in> mon.carrier (grp.mon (pam.grp G H)) = a \<in> H, " ^
          "(grp (pam.grp G H) by pam_grp)]; conditions [a \<in> H]",
        search NONE "cgrp (tw (pam.grp G H) H a)"),
      (*the view of a member, as it is written: under the key of the view, by the rule of the
        view and the rule of the member declared as grp*)
      ("the view of a member, as it is written",
        "found: mon (grp.mon (fam.grp G H)) by grp.mon [(grp (fam.grp G H) by fam_grp " ^
          "[cond H \<subseteq> mon.carrier (grp.mon G)])]; " ^
          "conditions [H \<subseteq> mon.carrier (grp.mon G)]",
        search (SOME 0) "mon (grp.mon (fam.grp G H))"),
      (*the member declared as mon is another name of the same structure, and the search takes
        it for another structure.  Where pam_grp was registered, the view of its conclusion was
        brought into its form, which is on pam.mon: the equation between the two members of
        pam has no condition.  So an entry stands under the key of pam.mon*)
      ("the same structure under the name of another member, no conditions",
        "found: mon (pam.mon (grp.mon G) H) by " ^
          "{grp (pam.grp ?G ?H) \<Longrightarrow> mon (pam.mon (grp.mon ?G) ?H)} " ^
          "[(grp (pam.grp G H) by pam_grp)]; conditions []",
        search (SOME 0) "mon (pam.mon (grp.mon G) H)"),
      (*the equation between the two members of fam has the conditions that both are
        structures, which nothing gave where fam_grp was registered: the view of its
        conclusion stayed as it is written, and nothing stands under the key of fam.mon*)
      ("the same structure under the name of another member, with conditions", "no plan",
        search NONE "mon (fam.mon (grp.mon G) H)"),
      (*no rule gives grp (gam.grp G H), so nothing proves the goal as it is written.  Its form
        is on gam.mon, by the equation between the two members of gam, whose conditions are
        the facts c and c' of the context; there the rule gam_mon applies, at the distance of
        the goal*)
      ("a goal that only its form proves",
        "found: mon (grp.mon (gam.grp G H)) by form [(mon (gam.mon (grp.mon G) H) by gam_mon " ^
          "[cond H \<subseteq> mon.carrier (grp.mon G)])]; " ^
          "conditions [H \<subseteq> mon.carrier (grp.mon G)]",
        search (SOME 0) "mon (grp.mon (gam.grp G H))")];
  \<close>

  text \<open>A goal whose form differs from it is two goals told: itself and the goal of its form.
    Here two branches go on from the goal: by the rule of the view to grp (pam.grp G H), and by
    the step to the form mon (pam.mon (grp.mon G) H), whose entry, the rule of the view on
    pam.grp ?G ?H (26 of CONCEPT_DESIGN_B_REASONING.md), comes to grp (pam.grp G H) as well:
    that goal is told once.  pam_grp proves it; its premise grp G, which the fact g gives, is
    discharged at the match and is no goal.  So three goals are told: the goal,
    grp (pam.grp G H) and the goal of the form.\<close>
  ML_val \<open>
    val ctxt = \<^context>;
    fun limited n s = S.search (Config.put Concept_Search.goal_limit n ctxt) NONE s;
    val view =
      "found: mon (grp.mon (pam.grp G H)) by grp.mon [(grp (pam.grp G H) by pam_grp" ^
      ")]; conditions []";
    val _ = S.expect
     [("the goals told", "3 goals, " ^ view, S.counted ctxt "mon (grp.mon (pam.grp G H))"),
      ("the limit on goals not reached", view, limited 3 "mon (grp.mon (pam.grp G H))"),
      ("the goal of the form is counted", "stopped",
        limited 2 "mon (grp.mon (pam.grp G H))"),
      (*a goal that is its own form is not told again in its form: the goal and the premise
        grp (pam.grp G H) of the entry that pam_grp's moved view item left (26 of
        CONCEPT_DESIGN_B_REASONING.md)*)
      ("a goal that is its form",
        "2 goals, found: mon (pam.mon (grp.mon G) H) by " ^
          "{grp (pam.grp ?G ?H) \<Longrightarrow> mon (pam.mon (grp.mon ?G) ?H)} " ^
          "[(grp (pam.grp G H) by pam_grp)]; conditions []",
        S.counted ctxt "mon (pam.mon (grp.mon G) H)")];
    (*with concept_fact_trace a search says which goals it has also tried in their forms; the
      trace prints them as the user sees them, the views of major parents hidden*)
    fun forms s = S.forms ctxt (fn ctxt' => S.search ctxt' NONE s);
    val _ = S.expect
     [("the trace: a goal and its form",
        "mon (pam.grp G H) ~> mon (pam.mon G H)",
        forms "mon (grp.mon (pam.grp G H))"),
      ("the trace: a goal that is its form", "", forms "mon (pam.mon (grp.mon G) H)"),
      ("the trace: a form with conditions",
        "mon (gam.grp G H) ~> mon (gam.mon G H)",
        forms "mon (grp.mon (gam.grp G H))")];
  \<close>

  text \<open>Without the fact that the member declared as mon is a structure, the equation between
    the two members of gam does not apply: the form of the goal is the goal itself, and
    nothing proves it.\<close>
  ML_val \<open>
    val ctxt = \<^context>;
    val form = S.I.form_prop o the o S.I.form_of_goal ctxt o S.goal ctxt;
    val _ = S.expect
     [("the form on the other member", "mon (gam.mon (grp.mon G) H)",
        S.show ctxt (form "mon (grp.mon (gam.grp G H))")),
      ("no form on the other member where a condition is not given",
        "mon (grp.mon (fam.grp G H))", S.show ctxt (form "mon (grp.mon (fam.grp G H))"))];
  \<close>
  show ?thesis ..
qed

text \<open>In the context of a theory, which is no proof body, the variable that mid_at leaves is
  not fixed under the name of the parameter above it when the theorem of tidy is made.\<close>

axiomatization G0 :: "'a grp" and wrapx :: "'a grp \<Rightarrow> 'a grp"
  where G0_grp: "grp G0"
    and wrapx_grp: "(\<And>x :: 'a. grp G) \<Longrightarrow> grp (wrapx G)"

declare G0_grp [concept_intro] and wrapx_grp [concept_intro]

ML \<open>
  val _ = S.expect
   [("a variable of the name of the parameter above it",
      "found: grp (wrapx (mid G0)) by wrapx_grp [!!x_. (grp (mid G0) by mid_at " ^
        "[cond ?x \<in> mon.carrier (grp.mon G0)])]; " ^
        "conditions [\<And>x. ?x \<in> mon.carrier (grp.mon G0)]",
      S.search \<^context> NONE "grp (wrapx (mid (G0 :: 'a grp)))")];
\<close>

text \<open>The former scheme of closing, rewriting and lookup, kept here as a comparison (6.2 of
  CONCEPT_DESIGN_B_REASONING.md)\<close>

ML \<open>
structure Former_Scheme =
struct

(*the conjuncts of the proposition of th, none where it is no conjunction.  The test comes
  first: HOLogic.conj_elim fails on Trueprop (f a b) only after instantiating its rule*)
fun conjuncts th =
  (case Thm.prop_of th of
    \<^Const_>\<open>Trueprop for \<^Const_>\<open>conj for _ _\<close>\<close> =>
      let val (th1, th2) = HOLogic.conj_elim th
      in maps (fn th' => (case conjuncts th' of [] => [th'] | ths => ths)) [th1, th2] end
  | _ => []);

(*th, then the conjuncts of its proposition*)
fun with_conjuncts th = th :: conjuncts th;

(*for c, in beta-eta normal form, a theorem of c among the premises and their conjuncts, each
  in beta-eta normal form, else an instance of a form of a fact in hand.  Nothing in c is
  instantiated*)
fun facts_in_hand ctxt prems c =
  (case
    find_first (fn th => Envir.beta_eta_contract (Thm.prop_of th) aconv c)
      (maps with_conjuncts prems)
   of
    SOME th => SOME (Conv.fconv_rule Drule.beta_eta_conversion th)
  | NONE => Concept_Reasoner.lookup_fact ctxt c);

(*a theorem of the conclusion ct of a subgoal by facts_in_hand, from the premises of the
  subgoal and those of the simplifier where it is looked up*)
fun looked_up ctxt prems ct =
  facts_in_hand ctxt (prems @ Simplifier.prems_of ctxt) (Envir.beta_eta_contract (Thm.term_of ct))
  |> Option.map (Thm.equal_elim (Thm.symmetric (Drule.beta_eta_conversion ct)));

(*the solver that looks up facts; else the condition, what follows the parameters and the
  hypotheses in force of the subgoal (Concept_Search.hypotheses_in_force), rewritten once as a
  whole as in asm_lr_rewrite, so that its own premises are assumed for its conclusion, in the
  given simpset at simp depth 0 or else in the closing simpset of the call.  The hypotheses in
  force are premises of the simplifier there, as they stand, and no rewrite rules, but for
  those that the simplifier had assumed around the outermost search, whose rules the closing
  simpset of the call has.  Closed where it becomes True or looked_up then gives it.  Outside
  the context of a solver: no hypothesis in force, the simpset of the context*)
fun rewriting_tac given ctxt =
  Simplifier.solver ctxt Concept_Search.lookup_solver ORELSE'
    Concept_Type.FOCUS_PREMS (fn {context = ctxt', prems, asms, concl, ...} =>
      let
        val in_force = Concept_Search.hypotheses_in_force ctxt';
        (*the hypotheses in force, each assumed as it stands (the focus has them in HHF normal
          form); the own premises of the condition as the focus has them*)
        val hyps = map Thm.assume (take in_force asms);
        val own = drop in_force prems;
        val cond = Drule.list_implies (map Thm.cprop_of own, concl);
        val simpset =
          (case given of
            SOME ss =>
              Concept_Type.put_closing_simpset (Concept_Type.closing_simpset ctxt' ss) ctxt'
              |> Simplifier.add_prems (Simplifier.prems_of ctxt')
          | NONE => ctxt');
        val rewriting = Simplifier.add_prems hyps simpset;
        val eq = (Simplifier.asm_lr_rewrite rewriting then_conv Drule.beta_eta_conversion) cond;
        val rhs = Thm.rhs_of eq;
        val closed =
          if Thm.term_of rhs aconv \<^prop>\<open>True\<close> then SOME @{thm TrueI}
          else looked_up ctxt' hyps rhs;
        (*the conclusion, from the condition and its own premises*)
        fun conclusion th = Drule.implies_elim_list (Thm.equal_elim (Thm.symmetric eq) th) own;
      in
        (case closed of
          SOME th => match_tac ctxt' [conclusion th] 1
        | NONE => no_tac)
      end) ctxt;

val contextual_rewriting = Simplifier.mk_solver "rewriting and lookup" (rewriting_tac NONE);

(*the closing of the former scheme in the contextual or the given simpset, with a bound on its
  steps or without*)
fun rewriting_and_lookup given bound : Concept_Search.closing =
  {solver =
    (case given of
      NONE => contextual_rewriting
    | SOME _ => Simplifier.mk_solver "rewriting and lookup" (rewriting_tac given)),
   bound = bound};

end
\<close>

end
