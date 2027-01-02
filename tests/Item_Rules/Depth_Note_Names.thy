(*The depth note of an entry that taking a completion apart gives (32.4 of
  CONCEPT_DESIGN_B_REASONING.md): its record names the variables brought in by their places in the
  entry, read from the renaming that was applied, also where a part has a variable of the same
  name.  zw_eq completes zw_rule to Pz (Suc ?x) \<Longrightarrow> zc (zg ?x), bringing in ?x; the item of zc,
  on a variable ?x of its own, is moved by the selector Simpset and so is stored: the entry
  zc (zg ?x) \<Longrightarrow> comm_group (zt ?x ?x1) has the completion's variable at place 0.  Whichever
  of the rule and the equation comes first.  zv_eq, the same on a variable v, is the control.  What
  is checked goes to depth_note_names.out*)
theory Depth_Note_Names
  imports Items_Base
begin

axiomatization zsub :: "'a group \<Rightarrow> nat \<Rightarrow> 'a group" and zt :: "nat \<Rightarrow> nat \<Rightarrow> int group"
  and Pz :: "nat \<Rightarrow> bool" and zw :: "nat \<Rightarrow> int group" and zg :: "nat \<Rightarrow> int group"

concept 'a zc = "'a group" + assumes zi: "comm_group (zsub \<S> x)"

axiomatization
  where zw_rule: "Pz n \<Longrightarrow> zc (zw n)"
    and zw_eq: "zw (Suc x) = zg x"
    and zv_eq: "zw (Suc v) = zg v"
    and zt_eq: "zsub (zg n) m = zt n m"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms zt_eq}))\<close>

ML \<open>
local
  structure R = Concept_Reasoner;
  val {check, finish, ...} = IT.checker \<^theory> "depth_note_names.out";
  fun entry thy =
    #2 (Thm.theory_attributes
      (map (Attrib.attribute_global thy) @{attributes [concept_intro]}) @{thm zw_rule} thy);
  fun feed name thy =
    Context.theory_map
      (R.add_instance_equations
        {declaration = R.Instance name, conditioned = false,
         rewrites = [Global_Theory.get_thm thy name], pos = Position.none}) thy;
  (*the note of the entry of the theory with this proposition, its types not counted*)
  fun note thy s =
    let val p = IT.shape (IT.prop (Proof_Context.init_global thy) s) in
      find_first (fn q => IT.shape q aconv p) (R.theory_propositions thy)
      |> Option.mapPartial (R.entry_note thy)
    end;
  val base = \<^theory>;
in
  val _ =
    ["zw_eq", "zv_eq"] |> List.app (fn name =>
      [("the rule first", base |> entry |> feed name),
       ("the equation first", base |> feed name |> entry)]
      |> List.app (fn (order, thy) =>
        check (name ^ ", " ^ order ^ ": the completion's variable is at place 0 of the part")
          (note thy "zc (zg ?x) \<Longrightarrow> comm_group (zt ?x ?y)" =
            SOME (SOME
              {walked = ["instance " ^ name], record = SOME {closed = true, brought = ([0], [])}},
              false))));
  val _ = finish ();
end
\<close>

end
