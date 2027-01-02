(*The value that further work stopped in the theory and continued in a proof gives
  (CONCEPT_ITEM_RULES_PLAN.md 6, the first of the three matters decided with the backward way;
  test 6 of 13): the entry of a supplementary activation is filed as a derived fact of the context
  first, so that context_facts expands its passed items.  What each case sees and what each check
  checks go to e3_check.out next to this theory*)
theory E3_Check
  imports Items_Base
begin

text \<open>A piece of further work stopped in the theory is continued in a proof; its supplementary
  activation runs on the entry fact' = kk (ki.kk cG), whose list has comm_group (gfun2 ?\<S>)
  marked by kk's item rule.  Filed as a derived fact of the context first, fact' has the passed
  items of kk expanded on it by context_facts.  Mutation: the supplementary activation not filing
  fact': the value, the candidate and the side effect are lost.\<close>

axiomatization cG :: "nat group" and gfun2 :: "'s \<Rightarrow> 'a group"

concept 'a kk = "'a group" + assumes kg: "comm_group (gfun2 \<S> :: 'a group)"

setup \<open>IT.inst "ki.kk" ["'a"] "Items_Base.group" [("G", "'a group")]
  [("carrier", "monoid.carrier (group.monoid G)"), ("mult", "monoid.mult (group.monoid G)"),
   ("one", "monoid.one (group.monoid G)"), ("inv", "group.inv G")]
  []\<close>
concept 'a ck = g :: "'a group" + assumes km: "Items_Base.monoid (group.monoid (ki.kk cG))"
concept 'a dk = "'a ck" + z :: bool
axiomatization d0 :: "nat dk"

text \<open>The instance facts of ki.kk come after ck: the list of ck has no item of the companion, and
  the further work of monoid (group.monoid (ki.kk cG)) has the companion kk (ki.kk cG) as its
  supplement.  The item is strengthened first (CONCEPT_STRENGTHEN_FIRST_PLAN.md 1.1, OS12): its
  further work is at the companion, which the table holds in its place.\<close>

axiomatization where
  ki_host: "concept (ki.kk G) \<Longrightarrow> Items_Base.group G"
  and ki_of_concept: "concept (ki.kk G) \<Longrightarrow> kk (ki.kk G)"
setup \<open>Concept_Package.add_instance_facts \<^const_name>\<open>ki.kk\<close>
  {destructions = [("ambient", @{thm ki_host})], of_concept = @{thm ki_of_concept}}\<close>

ML \<open>
local
  structure R = Concept_Reasoner;
  val i = string_of_int;
  val base = \<^theory>;
  val {note, check, finish} = IT.checker base "e3_check.out";

  fun extract th thy =
    #2 (Thm.theory_attributes
      (map (Attrib.attribute_global thy) @{attributes [extract_concepts]}) th thy);
  fun show thy = IT.show (Proof_Context.init_global thy);

  (*the work kept in a theory, a line for each piece*)
  fun kept thy = #pieces (R.stored_work thy);
  fun is_begun thy id = member (eq_pair (op =) (op aconv)) (#begun (R.stored_work thy)) id;
  fun kind 0 = "rules" | kind 1 = "instance" | kind _ = "further work";
  fun piece_line thy {kind = k, key, names, size, held} =
    kind k ^ " at " ^ show thy key ^ ", size " ^ i size ^ ", " ^ i (length held) ^
    " rules withheld, named under " ^ commas (map (show thy) names);
  fun work_lines thy =
    map (fn piece => "  kept: " ^ piece_line thy piece ^
      (if is_begun thy (#kind piece, #key piece) then " (begun)" else "")) (kept thy);

  (*the pieces begun, by the line of the trace "continued n pieces of work that the limit had
    stopped"*)
  fun first_line s = (case split_lines s of l :: _ => l | [] => "");
  fun begun_pieces said =
    said |> map first_line |> map_filter (fn l =>
      if String.isPrefix "concept extraction continued " l andalso
        String.isSuffix "that the limit had stopped" l
      then Int.fromString (hd (tl (space_explode " " (unprefix "concept extraction " l))))
      else NONE)
    |> Integer.sum;

  val y_fact = IT.fake base "ck (dk.ck d0)";
  val n_fact = IT.fake base "concept d0";
  val f_fact = IT.fake base "kk (ki.kk cG)";
  fun further thy = filter (fn {kind, ...} => kind = 2) (kept thy);
  fun registered n =
    IT.child ("E3_" ^ i n) [base] (Config.put_global R.extraction_limit n #> extract y_fact);
  val found = find_first (fn n => not (null (further (registered n)))) (0 upto 40);

  (*what a proof that assumes the facts sees: the pieces begun, context_facts {stated = false}
    for comm_group and kk, the values of comm_group ?G; each also written as a line*)
  fun observe thy label facts =
    let
      val ctxt0 =
        Proof_Context.init_global thy
        |> Config.put R.extraction_limit 100 |> Config.put R.extraction_trace true;
      val (ctxt, said) = IT.warned (R.extract_concepts (map (Thm.transfer thy) facts)) ctxt0;
      val values =
        Concept_Fact.concept_fact_tac
          {instantiate = true, conditions = true, max_distance = NONE, warn_goal_limit = false} ctxt 1
          (Goal.init (Thm.cterm_of ctxt (IT.prop ctxt "comm_group (?G :: nat group)")))
        |> Seq.list_of |> map (IT.show ctxt o Thm.prop_of o Goal.conclude);
      fun given C = map (IT.show ctxt o #1) (IT.given ctxt C);
      val cg = given "comm_group";
      val kk = given "kk";
      val begun = begun_pieces said;
    in
      note (label ^ ": pieces begun " ^ i begun);
      note (label ^ ": context_facts {stated = false} comm_group: " ^ commas cg);
      note (label ^ ": context_facts {stated = false} kk: " ^ commas kk);
      note (label ^ ": comm_group ?G: " ^ commas values);
      {begun = begun, cg = cg, kk = kk, values = values}
    end;

  val V = "comm_group (gfun2 (ki.kk cG))";
  val E = "kk (ki.kk cG)";
  fun lst xs = "[" ^ commas xs ^ "]";
  fun pins label {begun, cg, kk, values} (b, cg', kk', values') =
    (check (label ^ ": pieces begun is " ^ i b) (begun = b);
     check (label ^ ": context_facts {stated = false} comm_group is exactly " ^ lst cg') (cg = cg');
     check (label ^ ": context_facts {stated = false} kk is exactly " ^ lst kk') (kk = kk');
     check (label ^ ": the values of comm_group ?G are exactly " ^ lst values') (values = values'));
in
  val _ =
    (case found of
      NONE => check "some limit up to 40 leaves further work kept in the theory" false
    | SOME n =>
        let
          val thy = registered n;
          val _ = check ("limit 0 leaves the further work kept (found at " ^ i n ^ ")") (n = 0);
          val _ = List.app note (work_lines thy);
          (*OS12: at the companion, where it was at the item*)
          val _ =
            check "the work kept is the further work at kk (ki.kk cG), named under concept d0"
              (work_lines thy =
                ["  kept: further work at kk (ki.kk cG), size 4, 0 rules withheld, " ^
                 "named under concept d0, ck (dk.ck d0), kk (ki.kk cG)"]);
          val on_n = observe thy "N = concept d0" [n_fact];
          val on_y = observe thy "control Y = ck (dk.ck d0)" [y_fact];
          val on_f = observe thy "control fact' = kk (ki.kk cG)" [f_fact];
          val on_0 = observe thy "control nothing" [];
        in
          (*the value and the candidate, as before item rules*)
          check ("N = concept d0: comm_group ?G gives " ^ V) (member (op =) (#values on_n) V);
          check ("N = concept d0: context_facts {stated = false} comm_group contains " ^ V) (member (op =) (#cg on_n) V);
          check ("control Y = ck (dk.ck d0): comm_group ?G gives " ^ V) (member (op =) (#values on_y) V);
          check ("control Y = ck (dk.ck d0): context_facts {stated = false} comm_group contains " ^ V)
            (member (op =) (#cg on_y) V);
          (*the side effect (11 of the plan, item 12): the entry is a derived fact of the context
            of kk on this path*)
          check ("N = concept d0: the side effect: context_facts {stated = false} kk contains " ^ E)
            (member (op =) (#kk on_n) E);
          check ("control Y = ck (dk.ck d0): the side effect: context_facts {stated = false} kk contains " ^ E)
            (member (op =) (#kk on_y) E);
          (*the lists, pinned*)
          pins "N = concept d0" on_n (1, [V], [E], [V]);
          (*Y comes to the step itself, so nothing is continued at a meeting*)
          pins "control Y = ck (dk.ck d0)" on_y (0, [V], [E], [V]);
          (*fact' itself assumed: its stated row serves, nothing derived is filed for it*)
          pins "control fact' = kk (ki.kk cG)" on_f (1, [V], [], [V]);
          pins "control nothing" on_0 (0, [], [], [])
        end;
     finish ())
end
\<close>

end
