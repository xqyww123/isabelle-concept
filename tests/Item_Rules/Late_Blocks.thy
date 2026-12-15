(*Test 11 of the plan of part c (32.7 of CONCEPT_DESIGN_B_REASONING.md; D 11.4): a rule about an
  arbitrary structure registered inside a block completes the layers of the block whose bottom
  target is no locale or class, from the concept facts of their contextual parts.  Lc at a fact
  comm_monoid X of a layer stores the item of cmc there, cmc X \<Longrightarrow> cmy zs.  Each case declares
  Lc and deletes it after the block.  A block with assumptions gives the theory Lc with them as
  premises (32.7), and the layer is completed for that rule: it is deleted inside the block.  The
  block in a locale comes last, for the theory keeps the form of Lc that the interpretation gives
  it*)
theory Late_Blocks
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

concept 'a cmc = "'a comm_monoid" + assumes cc: "cmy zs"

axiomatization where Lc: "comm_monoid M \<Longrightarrow> Q M \<Longrightarrow> cmc M"

locale LL = fixes x :: nat
interpretation LL 0 .

concept_instance zcm: comm_monoid where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"
  sorry

bundle Lc_bundle = Lc [concept_intro]

ML \<open>
structure Blocks =
struct

(*Lc's product on the structure x of a layer, given as text: cmc x \<Longrightarrow> cmy zs*)
fun in_layer ctxt x =
  let val product = S1.prop ctxt ("cmc " ^ x ^ " \<Longrightarrow> cmy zs")
  in
    Concept_Reasoner.entries_for ctxt (S1.prop ctxt "cmy zs")
    |> filter (fn {rule, ...} => Thm.prop_of rule aconv product)
  end;

fun check ctxt x label expected =
  let val found = not (null (in_layer ctxt x)) in
    S1.pass (Proof_Context.theory_of ctxt) (found = expected)
      [label, "the layer has Lc's product on " ^ x ^ ": " ^ Value.print_bool found,
       "expected " ^ Value.print_bool expected]
  end;

(*whether the theory has recorded a rule concluding cmc: Lc, in any form*)
fun recorded ctxt =
  exists (fn {rule, ...}: Concept_Reasoner.entry =>
      (case Logic.strip_imp_concl (Thm.prop_of rule) of
        \<^Const_>\<open>Trueprop for \<open>Const (\<^const_name>\<open>cmc\<close>, _) $ _\<close>\<close> => true
      | _ => false))
    (Concept_Reasoner.arbitrary_structure_rules
      (Proof_Context.init_global (Proof_Context.theory_of ctxt)));

end
\<close>

text \<open>A concept's block: the layer has comm_monoid \<S>\<close>

context comm_monoid
begin
ML \<open>Blocks.check \<^context> "\<S>" "concept's block, before Lc" false\<close>
declare Lc [concept_intro]
ML \<open>Blocks.check \<^context> "\<S>" "concept's block, after Lc" true\<close>
end
declare Lc [concept_intro del]

text \<open>An unnamed block nested in a concept's block: the declaration in the nested block
  completes both layers at once\<close>

context comm_monoid
begin
context fixes N :: "int monoid"
begin
declare Lc [concept_intro]
ML \<open>Blocks.check \<^context> "\<S>" "unnamed block in a concept's block, after Lc" true\<close>
end
ML \<open>Blocks.check \<^context> "\<S>" "the concept's block, after the nested block ended" true\<close>
end
declare Lc [concept_intro del]

text \<open>An unnamed block over the theory that takes its assumption apart\<close>

context notes [[auto_concept_extraction]] fixes M :: "int monoid" assumes m: "comm_monoid M"
begin
declare Lc [concept_intro]
ML \<open>Blocks.check \<^context> "M" "unnamed block over the theory, after Lc" true\<close>
declare Lc [concept_intro del]
end

text \<open>An instance context: its bottom target is no locale; the goal holds there\<close>

context zcm
begin
declare Lc [concept_intro]
ML \<open>
  val _ = S1.pass \<^theory> (S1.proves \<^context> "Q zcm \<Longrightarrow> cmy zs" = "proved")
    ["instance context", "Q zcm \<Longrightarrow> cmy zs"];
\<close>
end
declare Lc [concept_intro del]

text \<open>A bundle brought into a block speaks: a warning only, the theory has no form of Lc and the
  layer is not completed\<close>

context includes Lc_bundle
  notes [[auto_concept_extraction]] fixes M :: "int monoid" assumes m: "comm_monoid M"
begin
ML \<open>
  val _ = S1.pass \<^theory> (not (Blocks.recorded \<^context>)) ["bundle", "the theory has no Lc"];
  val _ = Blocks.check \<^context> "M" "bundle in a block" false;
\<close>
end

text \<open>concept_extraction completes a layer as concept_intro does\<close>

context comm_monoid
begin
declare Lc [concept_extraction]
ML \<open>Blocks.check \<^context> "\<S>" "concept's block, Lc by concept_extraction" true\<close>
end
declare Lc [concept_extraction del]

text \<open>A deletion inside a block takes effect in the theory alone: the layer keeps what Lc
  completed there until the block ends (32.7)\<close>

context comm_monoid
begin
declare Lc [concept_intro]
declare Lc [concept_intro del]
ML \<open>
  val _ = S1.pass \<^theory> (not (Blocks.recorded \<^context>)) ["deletion in a block", "the theory has no Lc"];
  val _ = Blocks.check \<^context> "\<S>" "deletion in a block, the layer keeps Lc's item" true;
\<close>
end

text \<open>A block in a locale: its working level speaks, for the declaration reaches the theory
  only through the interpretation of LL, as a rule with the block's assumption as a premise
  (32.7); a warning only, and the layer is not completed\<close>

context LL
begin
context notes [[auto_concept_extraction]] fixes M :: "int monoid" assumes m: "comm_monoid M"
begin
declare Lc [concept_intro]
ML \<open>Blocks.check \<^context> "M" "block in a locale" false\<close>
end
end

ML \<open>S1.finish \<^theory>\<close>

end
