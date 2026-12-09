(*The names of the item rules of a concept (CONCEPT_ITEM_RULES_PLAN.md 3): an item rule that
  states what the stored fact of a header assumption states has that name; the others are the
  fact C.item_rules, in the order of the list; nothing is bound where there are none.  What each
  concept has goes to item_rule_names_test.out next to this theory*)
theory Item_Rule_Names_Test
  imports Concept.Concept
begin

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a comm_monoid = "'a monoid"
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
concept 'a comm_group = "'a group" + assumes cm: "comm_monoid (group.monoid \<S>)"

axiomatization units :: "'a monoid \<Rightarrow> 'a group"

concept 'a ufield = "'a monoid" + assumes uc: "comm_group (units \<S>)"
concept 'a twin = a :: "'a group" + b :: "'a group"
  + assumes ta: "comm_group a" and tb: "comm_group b"
concept 'a twinr = "'a twin" + assumes tr: "True"
concept 'a twin2 = a :: "'a group" + b :: "'a group"
  + assumes ab: "comm_group a \<and> comm_group b"
concept 'a twin3 = a :: "'a group" + b :: "'a group"
  + assumes ab [THEN conjunct1]: "comm_group a \<and> comm_group b"
concept 'a mixed = a :: "'a group" + b :: "'a group" + c :: "'a group"
  + assumes ta: "comm_group a" and bc: "comm_group b \<and> comm_group c"
concept 'a graded = comp :: "nat \<Rightarrow> 'a group" + assumes gc: "comm_group (comp i)"
concept 'a graded2 = comp :: "nat \<Rightarrow> 'a group"
  + assumes gc: "\<forall>i. comm_group (comp i)"
concept 'a graded3 = comp :: "nat \<Rightarrow> 'a group"
  + assumes gc [rule_format]: "\<forall>i. comm_group (comp i)"

ML \<open>
  val out_path =
    Path.append (Resources.master_directory \<^theory>) (Path.basic "item_rule_names_test.out");
  val _ = File.write out_path "";
  fun out s = File.append out_path (s ^ "\n");
  fun check name b = if b then () else error ("item rule names test: " ^ name);
  val R = Concept_Reasoner.rule_prop;
  fun concept_name thy c = Sign.intern_const thy c;
  (*the theorems of C.item_rules, none where it is not bound*)
  fun item_rules_fact thy C =
    these (try (Global_Theory.get_thms thy) (Long_Name.append C Concept_Package.item_rules));
  (*the item rules of C that C.item_rules has, given by their places in the list*)
  fun expect thy c places =
    let
      val C = concept_name thy c;
      val rules = Concept_Reasoner.item_rules_of thy C;
      val fact = item_rules_fact thy C;
      val ctxt = Proof_Context.init_global thy;
      val show = Protocol_Message.clean_output o Syntax.string_of_term ctxt o Thm.prop_of;
      val _ =
        out (c ^ ": " ^ string_of_int (length rules) ^ " item rules; item_rules: " ^
          (if null fact then "not bound" else commas (map show fact)));
    in
      check (c ^ ": the theorems of item_rules")
        (map R fact = map (fn i => R (nth rules i)) places)
    end;
  (*every item rule of C is a theorem of a header assumption of C or of C.item_rules*)
  fun all_named thy c =
    let
      val C = concept_name thy c;
      val stated =
        #components (Concept_Package.the_concept thy C)
        |> map_filter (fn {kind = Concept_Package.Edge _, name = SOME a, ...} => SOME a
            | {kind = Concept_Package.Plain, name = SOME a, ...} => SOME a
            | _ => NONE)
        |> map (fn a => R (Global_Theory.get_thm_name thy (a, Position.none)));
      val named = stated @ map R (item_rules_fact thy C);
    in
      check (c ^ ": every item rule is named")
        (forall (fn rule => member (op aconv) named (R rule))
          (Concept_Reasoner.item_rules_of thy C))
    end;
\<close>

ML \<open>
  val thy = \<^theory>;
  val _ = expect thy "ufield" [];
  val _ = expect thy "twin" [];
  val _ = expect thy "twinr" [];
  val _ = expect thy "twin2" [0, 1];
  val _ = expect thy "twin3" [1];
  val _ = expect thy "mixed" [1, 2];
  val _ = expect thy "graded" [];
  val _ = expect thy "graded2" [0];
  val _ = expect thy "graded3" [];
  val _ =
    check "twin2 has two item rules"
      (length (Concept_Reasoner.item_rules_of thy "Item_Rule_Names_Test.twin2") = 2);
  val _ =
    List.app (all_named thy)
      ["ufield", "twin", "twinr", "twin2", "twin3", "mixed", "graded", "graded2", "graded3"];
\<close>

text \<open>In the block of the concept, item_rules reads C.item_rules.\<close>

context twin2
begin

ML \<open>
  val _ =
    check "item_rules in the block of twin2"
      (map Thm.prop_of (Proof_Context.get_thms \<^context> Concept_Package.item_rules) =
        map Thm.prop_of (item_rules_fact \<^theory> "Item_Rule_Names_Test.twin2"));
\<close>

end

end
