(*Stopped work named under an entry that has premises goes on where an activation meets the entry
  (CONCEPT_ITEM_RULES_PLAN.md 14, item 2, the work stopped under an item that is passed over): the key
  filter of the meeting reads the key of a name off its conclusion, so that work named under
  Pp \<Longrightarrow> C t is met, in a proof and in the theory.  Each check is an assertion; what the cases see
  goes to meet_proof_p.out and meet_kept_p.out next to this theory*)
theory Items_Meet
  imports Items_Base
begin

text \<open>The instance group.sub of group, whose premise relsub H G is a further relation, and a concept
  whose assumption is on it.\<close>

axiomatization relsub :: "'a set \<Rightarrow> 'a group \<Rightarrow> bool"

setup \<open>IT.inst "group.sub" ["'a"] "Items_Base.group" [("G", "'a group"), ("H", "'a set")]
  [("carrier", "H"), ("mult", "monoid.mult (group.monoid G)"),
   ("one", "monoid.one (group.monoid G)"), ("inv", "group.inv G")]
  ["relsub H G"]\<close>

axiomatization where
  sub_host: "concept (group.sub G H) \<Longrightarrow> Items_Base.group G"
  and sub_rel: "concept (group.sub G H) \<Longrightarrow> relsub H G"
  and sub_of_concept: "concept (group.sub G H) \<Longrightarrow> Items_Base.group (group.sub G H)"

setup \<open>Concept_Package.add_instance_facts \<^const_name>\<open>group.sub\<close>
  {destructions = [("ambient", @{thm sub_host}), ("rel", @{thm sub_rel})],
   of_concept = @{thm sub_of_concept}}\<close>

concept 'a xs1 = G: "'a group" + H :: "'a set"
  + assumes sm: "Items_Base.monoid (group.monoid (group.sub (xs1.G \<S>) H))"

axiomatization fg :: "'a group \<Rightarrow> 'a set \<Rightarrow> 'a group"
  where fg_rule: "relsub Hx Gx \<Longrightarrow> Items_Base.group Gx \<Longrightarrow> Items_Base.group (fg Gx Hx)"

declare fg_rule [concept_intro]

section \<open>In a proof\<close>

text \<open>A premise Pp on both facts: s, stated at the limit 1, has its taking apart of group.sub ...
  refused and recorded under its entry Pp \<Longrightarrow> group (group.sub (xs1.G X) (xs1.H X)); the activation
  of Pp \<Longrightarrow> xs1 X meets that entry and the work goes on, so nothing stays stopped.  The observable
  is destruction_state: stopped work after s, none after x.  Mutation: name_key reading only C t
  (the key of every name with premises is "?", never met): the piece stays stopped.\<close>

ML \<open>
  val meet_out = Path.append (Resources.master_directory \<^theory>) (Path.basic "meet_proof_p.out");
  val _ = File.write meet_out "";
  fun meet_note ctxt label =
    let val {stopped, ...} = Concept_Reasoner.destruction_state ctxt in
      File.append meet_out (label ^ ": stopped " ^
        commas (map (fn (t, names) =>
          IT.show ctxt t ^ " under " ^ commas (map (IT.show ctxt) names)) stopped) ^ "\n");
      stopped
    end;
\<close>

axiomatization Pp :: bool

lemma
  fixes X :: "'a xs1"
  shows "(Pp \<Longrightarrow> Items_Base.group (group.sub (xs1.G X) (xs1.H X))) \<Longrightarrow> (Pp \<Longrightarrow> xs1 X) \<Longrightarrow> True"
proof -
  note [[concept_extraction_limit = 1]]
  assume s [extract_concepts]: "Pp \<Longrightarrow> Items_Base.group (group.sub (xs1.G X) (xs1.H X))"
  ML_val \<open>\<^assert> (not (null (meet_note \<^context> "after s")))\<close>
  note [[concept_extraction_limit = 100]]
  assume x [extract_concepts]: "Pp \<Longrightarrow> xs1 X"
  ML_val \<open>\<^assert> (null (meet_note \<^context> "after x"))\<close>
  show True ..
qed

section \<open>In the theory\<close>

text \<open>A premise Pp0 on both facts: s0, declared at the limit 1, leaves a piece named under
  Pp0 \<Longrightarrow> group (group.sub (xs1.G X0) (xs1.H X0)) in the theory (stored_work); the activation of
  Pp0 \<Longrightarrow> xs1 X0 in a proof meets it, so the piece is taken in (taken_pieces) and goes on (nothing
  stays stopped).  Mutation: name_key reading only C t (the key of the name is "?"): no piece is
  kept.\<close>

axiomatization Pp0 :: bool and X0 :: "nat xs1"
  where s0: "Pp0 \<Longrightarrow> Items_Base.group (group.sub (xs1.G X0) (xs1.H X0))"

declare [[concept_extraction_limit = 1]]
declare s0 [extract_concepts]
declare [[concept_extraction_limit = 100]]

ML \<open>
  val kept_out = Path.append (Resources.master_directory \<^theory>) (Path.basic "meet_kept_p.out");
  val {pieces, ...} = Concept_Reasoner.stored_work \<^theory>;
  val _ = File.write kept_out ("kept pieces: " ^ string_of_int (length pieces) ^ "; names: " ^
    commas (maps (fn {names, ...} => map (IT.show \<^context>) names) pieces) ^ "\n");
  val _ = \<^assert> (not (null pieces));
\<close>

lemma
  assumes x: "Pp0 \<Longrightarrow> xs1 X0"
  shows True
proof -
  note x [extract_concepts]
  ML_val \<open>
    val taken = Concept_Reasoner.taken_pieces \<^context>;
    val {stopped, ...} = Concept_Reasoner.destruction_state \<^context>;
    val _ = File.append kept_out ("taken: " ^ string_of_int (length taken) ^ "; stopped after x: " ^
      string_of_int (length stopped) ^ "\n");
    val _ = \<^assert> (not (null taken));
    val _ = \<^assert> (null stopped);
  \<close>
  show True ..
qed

end
