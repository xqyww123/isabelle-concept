(*The depth note of an entry that taking a completion apart gives (32.4 of
  CONCEPT_DESIGN_B_REASONING.md): its record names the variables brought in by their places in the
  entry, read from the renaming that was applied, also where a part keeps a variable of the same
  name.  zw_eq completes zw_rule to Pz (Suc ?x) \<Longrightarrow> comm_group (zprod (zg ?x) (zg ?x)),
  bringing in ?x; on it zx gives \<forall>y. comm_group (zsub (zg x) y), whose spec leaves ?x too:
  the entry Pz (Suc ?x) \<Longrightarrow> comm_group (zsub (zg ?x) ?x1) has the completion's variable
  at place 0.  Fed as an instance feeds its equations, the completion is taken apart; as a concept
  feeds them, it is stored alone and the late pass of zx walks it (32.5); in every order.
  zv_eq, the same on a variable v, is the control.  What is checked goes to depth_note_names.out*)
theory Depth_Note_Names
  imports Items_Base
begin

axiomatization zprod :: "'a group \<Rightarrow> 'b group \<Rightarrow> ('a \<times> 'b) group"
  and zsub :: "'a group \<Rightarrow> nat \<Rightarrow> 'a group"
  and Pz :: "nat \<Rightarrow> bool" and zw :: "nat \<Rightarrow> (int \<times> int) group" and zg :: "nat \<Rightarrow> int group"

axiomatization
  where zx: "comm_group (zprod G H) \<Longrightarrow> \<forall>y. comm_group (zsub G y)"
    and zw_rule: "Pz n \<Longrightarrow> comm_group (zw n)"
    and zw_eq: "zw (Suc x) = zprod (zg x) (zg x)"
    and zv_eq: "zw (Suc v) = zprod (zg v) (zg v)"

ML \<open>
local
  structure R = Concept_Reasoner;
  val {check, finish, ...} = IT.checker \<^theory> "depth_note_names.out";
  fun declared text name thy =
    let
      val ctxt = Proof_Context.init_global thy;
      val toks =
        Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
      val src =
        Attrib.check_src ctxt
          (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
      val th = Global_Theory.get_thm thy name;
    in #2 (Thm.theory_attributes [Attrib.attribute_global thy src] th thy) end;
  fun feed declaration name thy =
    Context.theory_map
      (R.add_instance_equations
        {declaration = declaration, conditioned = false,
         rewrites = [Global_Theory.get_thm thy name], pos = Position.none}) thy;
  (*the note of the entry of the theory with this proposition, its types not counted*)
  fun note thy s =
    let val p = IT.shape (IT.prop (Proof_Context.init_global thy) s) in
      find_first (fn q => IT.shape q aconv p) (R.theory_propositions thy)
      |> Option.mapPartial (R.entry_note thy)
    end;
  val base = \<^theory>;
  val rule = declared "concept_extraction" "zx" and entry = declared "concept_intro" "zw_rule";
in
  val _ =
    [("x, as an instance", feed (R.Instance "zw_eq") "zw_eq", "instance zw_eq", true),
     ("x, as a concept", feed (R.Concept_Definition "zw_eq") "zw_eq", "concept zw_eq", false),
     ("v, as an instance", feed (R.Instance "zv_eq") "zv_eq", "instance zv_eq", true)]
    |> List.app (fn (how, equation, name, closed) =>
      [("zx, zw_rule, the equation", base |> rule |> entry |> equation),
       ("zw_rule, the equation, zx", base |> entry |> equation |> rule),
       ("zx, the equation, zw_rule", base |> rule |> equation |> entry)]
      |> List.app (fn (order, thy) =>
        check (how ^ ", " ^ order ^ ": the completion's variable is at place 0 of the part")
          (note thy "Pz (Suc ?x) \<Longrightarrow> comm_group (zsub (zg ?x) ?y)" =
            SOME (SOME {walked = [name], record = SOME {closed = closed, brought = ([0], [])}},
              false))));
  val _ = finish ();
end
\<close>

end
