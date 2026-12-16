(*The world of test 7 of the plan of part c (38.2 step 0 of CONCEPT_DESIGN_B_REASONING.md): the
  forward rule hd with the equation derived (FG ?k) = FG (Suc ?k), which the completion and the
  late pass take through each other; and hd_all, hd without its premise en, which is an entailment
  that the user registers (30).  fgp is fg under a premise, so that it alone proves no goal about
  FG (Suc k).  The tests feed the equation as the declaration of a concept,
  whose completions are stored alone, or of an instance, whose completions are taken apart (32.4)*)
theory Late_FG_World
  imports Late_World
begin

consts FG :: "nat \<Rightarrow> 'a group" derived :: "'a group \<Rightarrow> 'a group" en :: "'a group \<Rightarrow> bool"

concept 'a has_derived = "'a group" + assumes dg: "group (derived \<S>)"

axiomatization where
  hd: "group G \<Longrightarrow> en G \<Longrightarrow> has_derived G"
  and hd_all: "group G \<Longrightarrow> has_derived G"
  and fg: "group (FG k)"
  and fgp: "Pl k \<Longrightarrow> group (FG k)"
  and dfg: "derived (FG k) = FG (Suc k)"

text \<open>For the limit (test 3, test 8b): Lf at a cg fact on G stores the item chn (FCS G 0) of
  cgf, where hc begins the chain of FCS G, which only the limit ends.  Each walk has a chain of
  its own structure; the chain is on a concept of its own, so that no rule acts at cgf G but
  Lf's items\<close>

concept 'a chn = elems :: "'a set"
consts FCS :: "'a group \<Rightarrow> nat \<Rightarrow> 'a chn" dc :: "'a chn \<Rightarrow> 'a chn" en2 :: "'a chn \<Rightarrow> bool"
concept 'a has_dc = "'a chn" + assumes dcc: "chn (dc \<S>)"
concept 'a cgf = "'a group" + assumes f: "chn (FCS \<S> 0)"

axiomatization where
  hc: "chn C \<Longrightarrow> en2 C \<Longrightarrow> has_dc C"
  and dfc: "dc (FCS G k) = FCS G (Suc k)"
  and Lf: "cg G \<Longrightarrow> Pl G \<Longrightarrow> cgf G"

ML \<open>
structure FG =
struct

(*the goals of the test, each with whether concept_fact proves it*)
fun goals ctxt =
  ["group (FG (Suc k))", "has_derived (FG k) \<Longrightarrow> group (FG (Suc k))",
   "en (FG k) \<Longrightarrow> has_derived (FG k)", "en (FG (Suc k)) \<Longrightarrow> group (derived (FG (Suc k)))"]
  |> map (fn s => s ^ ": " ^ S1.proves ctxt s);

(*how deep the chain of FCS g has gone in the table: the most Suc above 0 in FCS g (Suc (... 0))*)
fun depth g thy =
  let
    fun sucs (Const (\<^const_name>\<open>Suc\<close>, _) $ t) = Option.map (fn n => n + 1) (sucs t)
      | sucs (Const (\<^const_name>\<open>Groups.zero\<close>, _)) = SOME 0
      | sucs _ = NONE;
    fun at (Const (\<^const_name>\<open>FCS\<close>, _) $ h $ t) = if h aconv g then the_list (sucs t) else []
      | at (t $ u) = at t @ at u
      | at (Abs (_, _, t)) = at t
      | at _ = [];
  in fold (fn p => fn d => fold Integer.max (at p) d) (Concept_Reasoner.theory_propositions thy) ~1 end;

fun check ctxt label =
  let val thy = Proof_Context.theory_of ctxt in
    S1.pass thy true [label, "ended", "entries " ^ string_of_int (length (Late.table thy))];
    List.app (S1.note thy o prefix "  ") (goals ctxt)
  end;

end
\<close>

end
