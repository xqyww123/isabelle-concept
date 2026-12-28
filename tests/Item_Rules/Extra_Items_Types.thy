(*The items of a row that a premise of the row gives are not extra (31.2 of
  CONCEPT_DESIGN_B_REASONING.md), also where the walked concept and the row's concept leave their
  types unrelated: the two structure terms are unified with their types.  rich2_intro, a rule
  about an arbitrary monoid M with the premise group (mark2 M), is declared on the world of
  Own_Steps_Base, and the late pass walks the rows of the theory's entries; the loops that it
  stops are counted in the message of loops, read as Late_Block_Warn reads it: at 37 places,
  three shown and 34 counted.  With the structure terms unified without their types, two rounds
  more are stopped, at \<lbrakk>comm_group G; comm_group K\<rbrakk> \<Longrightarrow> twin (pair G K), at its components a
  and b: 39 places.  What is checked goes to extra_items_types.out*)
theory Extra_Items_Types
  imports Own_Steps_Base
begin

axiomatization mark2 :: "'a monoid \<Rightarrow> 'a group"

concept 'a rich2 = "'a monoid" + assumes m2: "Items_Base.group (mark2 \<S>)"

axiomatization where rich2_intro:
  "concept (M :: 'a monoid) \<Longrightarrow> Items_Base.group (mark2 M) \<Longrightarrow> rich2 M"

ML \<open>
local
  val {check, note, finish} = IT.checker \<^theory> "extra_items_types.out";
  fun declare thy =
    #2 (Thm.theory_attributes
      (map (Attrib.attribute_global thy) @{attributes [concept_intro]}) @{thm rich2_intro} thy);
  val (_, warnings) = IT.warned declare \<^theory>;
  val loops = filter (String.isPrefix "concept extraction stopped loops of rules") warnings;
  val _ = List.app (note o OS.one_line) loops;
in
  val _ =
    check "rich2_intro declared: one message of loops, at 37 places, 34 of them counted"
      (case loops of
        [msg] =>
          String.isPrefix
            "concept extraction stopped loops of rules after one round, at 37 places:" msg andalso
          List.last (split_lines msg) = "  and 34 more places"
      | _ => false);
  val _ = finish ();
end
\<close>

end
