(*the attributes in the block of a concept and in the context of an instance (concept A1,
  2026-12-13): an argument is read where the user writes it, and an attribute that is left
  reaches the theory and every level of the block with the theorem, its arguments having left
  the block with it (Concept_Package.Global_Facts), a fact among them as a fact that exists
  already (BA7).  The checks BA1 to BA10 of
  ai-artifacts/CONCEPT_ATTRIBUTE_ARGS_EXPORT_PLAN.md, section 11; the lemmas are proved from the
  assumptions of the headers.  BA11: the consumes of a rule with case names (the owner,
  2026-12-25)*)
theory Block_Attribute_Test
  imports Header_Attribute_Test
begin

section \<open>What the checks share\<close>

ML \<open>
structure BA =
struct

(*the theory of a context, as a generic context*)
fun theory_of ctxt = Context.Theory (Proof_Context.theory_of ctxt);

(*the latest n terms that Recorded has, the earliest first*)
fun latest n context = rev (take n (Recorded.get context));

(*whether th is an extended congruence rule of the simpset of ctxt*)
fun extended_cong ctxt th =
  exists (exists (fn th' => Thm.eq_thm_prop (th, th')) o #2)
    (#extended_congs (Raw_Simplifier.dest_extended (Simplifier.simpset_of ctxt)));

(*whether th is a rule of the table of entailments*)
fun entailment_rule context th =
  exists (fn th' => Thm.eq_thm_prop (th, th')) (Cong_Entailment.dest_rules context);

(*the terms that are arguments of the attributes on the facts that Noted hands out, the latest
  first*)
structure Noted_Terms = Theory_Data
(
  type T = term list;
  val empty = [];
  val merge = Library.merge (op aconv);
);

(*a declaration in a block that records what its morphism makes of the structure, with the
  mark of declaring again or without it*)
fun record_structure redeclare lthy =
  let
    val S = Syntax.read_term lthy "\<S>";
    val declaration =
      Local_Theory.declaration {syntax = false, pervasive = false, pos = \<^here>}
        (fn phi => Recorded.map (cons (Morphism.term phi S)));
  in (if redeclare then Local_Theory.redeclare declaration else declaration) lthy end;

(*what such a declaration has recorded in the theory, at the target context and at the working
  context of a block*)
fun recorded_at lthy =
  map (hd o Recorded.get)
    [theory_of lthy, Context.Proof (Local_Theory.target_of lthy), Context.Proof lthy];

(*the structure of a block, schematic or fixed*)
fun schematic (Var (("\<S>", _), _)) = true
  | schematic _ = false;
fun fixed (Free ("\<S>", _)) = true
  | fixed _ = false;

(*in a proof that includes a bundle of the reflexivity of the field rx of the concept c: the
  relation is registered, and the term recorded is rx on the very variable of the stored
  reflexivity th*)
fun included c th ctxt =
  (\<^assert> (HA.registered_in ctxt "rx a b");
   \<^assert> (HA.on_variable_of th c (hd (Recorded.get (Context.Proof ctxt)))));

end
\<close>

setup \<open>
  Context.theory_map (Concept_Package.Noted.add 1 (fn ({facts, ...}: Concept_Package.noted) =>
    Local_Theory.background_theory (BA.Noted_Terms.map (fold cons (HA.argument_terms facts)))))
\<close>


section \<open>BA1: the shape that the session TAT writes\<close>

text \<open>A header without attributes; in the block the transitivity, the reflexivity and the
  symmetry of the field rx, and the congruence of f, the relation written by the short name of
  the field.\<close>

concept 'a ba_tat = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool" + f :: "'a \<Rightarrow> 'a"
  + assumes ax_trans: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z"
    and ax_refl: "rx x x" and ax_sym: "rx x y \<Longrightarrow> rx y x"
    and ax_f: "rx x y \<Longrightarrow> rx (f x) (f y)"

context ba_tat begin
lemma rx_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" by (rule ax_trans[OF ba_tat_axiom])
lemma rx_refl [cong "rx"]: "rx x x" by (rule ax_refl[OF ba_tat_axiom])
lemma rx_sym [sym]: "rx x y \<Longrightarrow> rx y x" by (rule ax_sym[OF ba_tat_axiom])
lemma f_cong [cong "rx"]: "rx x y \<Longrightarrow> rx (f x) (f y)" by (rule ax_f[OF ba_tat_axiom])
ML \<open>
  val _ = \<^assert> (HA.registered_in \<^context> "rx a b");
  val _ = \<^assert> (BA.extended_cong \<^context> @{thm f_cong});
\<close>
end

ML \<open>
  val _ = \<^assert> (HA.registered \<^theory> (HA.statement "ba_tat"));
  val _ = \<^assert> (BA.extended_cong \<^context> @{thm ba_tat.f_cong});
\<close>

context ba_tat begin
ML \<open>val _ = \<^assert> (HA.registered_in \<^context> "rx a b")\<close>
end

concept_instance tat_nat: ba_tat
  where carrier = "UNIV :: nat set" (transparent)  rx = "\<lambda>x y. even x = even y" (transparent)  f = "\<lambda>x. x + 2" (transparent)
  by auto

context tat_nat begin
ML \<open>val _ = \<^assert> (HA.registered_in \<^context> "rx a b")\<close>
end

text \<open>With the relation's own congruence rule, as Condition_Solver_Slot_Test has it for a
  relation of a header, simp proves the congruence of f: on a structure variable, at the
  instance, in the block\<close>

lemma ba_tat_rx_cong [cong "ba_tat.rx ?G"]:
  "ba_tat G \<Longrightarrow> G = G' \<Longrightarrow> ba_tat.rx G x x' \<Longrightarrow> ba_tat.rx G y y' \<Longrightarrow>
    ba_tat.rx G x y = ba_tat.rx G' x' y'"
  by (metis ba_tat.ax_sym ba_tat.ax_trans)

ML \<open>
  val _ =
    \<^assert> (simp_proves_in \<^context>
      ("ba_tat (G :: 'a ba_tat) \<Longrightarrow> ba_tat.rx G a b \<Longrightarrow> " ^
        "ba_tat.rx G (ba_tat.f G a) (ba_tat.f G b)"));
  val _ =
    \<^assert> (simp_proves_in \<^context>
      "ba_tat.rx tat_nat a b \<Longrightarrow> ba_tat.rx tat_nat (ba_tat.f tat_nat a) (ba_tat.f tat_nat b)");
\<close>

context ba_tat begin
ML \<open>val _ = \<^assert> (simp_proves_in \<^context> "rx a b \<Longrightarrow> rx (f a) (f b)")\<close>
end


section \<open>BA2: the relation written in three ways\<close>

text \<open>The short name of the field; the structure written out; the structure as a schematic
  variable.  Each registers the relation of the field on a schematic structure: in the block a
  statement about another structure is one of it too.\<close>

concept 'a ba_short = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes ax_trans: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" and ax_refl: "rx x x"
concept 'a ba_fixed = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes ax_trans: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" and ax_refl: "rx x x"
concept 'a ba_schematic = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes ax_trans: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" and ax_refl: "rx x x"

context ba_short begin
lemma rx_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" by (rule ax_trans[OF ba_short_axiom])
lemma rx_refl [cong "rx"]: "rx x x" by (rule ax_refl[OF ba_short_axiom])
ML \<open>
  val _ = \<^assert> (HA.registered_in \<^context> "rx a b");
  val _ = \<^assert> (HA.registered_in \<^context> (HA.statement "ba_short"));
\<close>
end

context ba_fixed begin
lemma rx_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" by (rule ax_trans[OF ba_fixed_axiom])
lemma rx_refl [cong "ba_fixed.rx \<S>"]: "rx x x" by (rule ax_refl[OF ba_fixed_axiom])
ML \<open>
  val _ = \<^assert> (HA.registered_in \<^context> "rx a b");
  val _ = \<^assert> (HA.registered_in \<^context> (HA.statement "ba_fixed"));
\<close>
end

context ba_schematic begin
lemma rx_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z"
  by (rule ax_trans[OF ba_schematic_axiom])
lemma rx_refl [cong "ba_schematic.rx ?\<S>"]: "rx x x" by (rule ax_refl[OF ba_schematic_axiom])
ML \<open>
  val _ = \<^assert> (HA.registered_in \<^context> "rx a b");
  val _ = \<^assert> (HA.registered_in \<^context> (HA.statement "ba_schematic"));
\<close>
end

ML \<open>
  val _ =
    List.app (fn c => \<^assert> (HA.registered \<^theory> (HA.statement c)))
      ["ba_short", "ba_fixed", "ba_schematic"];
\<close>


section \<open>BA3: the argument that is left\<close>

text \<open>The block's next command, the theory and the facts that Noted hands out record the same
  term: the field on a schematic variable, the very variable of the stored theorem.  The concept
  serves BA4, BA5, BA7, BA8 and BA9 too, which register nothing in the theory.\<close>

concept 'a ba_args = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool" + ry :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes ax_refl: "rx x x"

context ba_args begin
lemma rx_refl0: "rx x x" by (rule ax_refl[OF ba_args_axiom])
lemma rx_refl_recorded [recorded_pattern "rx"]: "rx x x" by (rule ax_refl[OF ba_args_axiom])
ML \<open>
  val _ =
    let val on_variable = HA.on_variable_of @{thm rx_refl_recorded} \<^const_name>\<open>ba_args\<close> in
      \<^assert> (on_variable (hd (Recorded.get (Context.Proof \<^context>))));
      \<^assert> (on_variable (hd (Recorded.get (BA.theory_of \<^context>))));
      \<^assert> (on_variable (hd (BA.Noted_Terms.get (Proof_Context.theory_of \<^context>))))
    end;
\<close>
end


section \<open>BA4: another field is not the relation\<close>

text \<open>Refused at the first execution, with the local form in the text.\<close>

ML \<open>
  val _ =
    ["cong \"ry\"", "cong \"ba_args.ry \<S>\""] |> List.app (fn att =>
      HA.check
        (run_in \<^theory>
          ("context ba_args begin\n" ^
            "lemma r [" ^ att ^ "]: \"rx x x\" by (rule ax_refl[OF ba_args_axiom])\n" ^
            "end"))
        "The conclusion is not a statement of the relation \"ry\":\nrx x x");
\<close>


section \<open>BA5: a refusal that only the stored theorem draws\<close>

text \<open>The structure does not occur in the relation: the local form has no condition, the
  global form has one on the structure.  The working context refuses the global form, which the
  message shows (as T11); printed where \<S> is fixed, its structure variable is \<S>'.\<close>

ML \<open>
  val _ =
    HA.check
      (run_in \<^theory>
        ("context ba_args begin\n" ^
          "lemma g_refl [cong \"hueq\"]: \"hueq (x :: 'a) x\" by (simp add: hueq_def)\n" ^
          "end"))
      ("A condition of this rule mentions the variable \<S>', which does not occur in the " ^
        "relation hueq; for efficiency, the simplifier does not allow this:\n" ^
        "ba_args \<S>' \<Longrightarrow> hueq x x");
\<close>


section \<open>BA6: an entailment between two relations\<close>

concept 'a ba_ent = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool" + ry :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes ax_trans: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" and ax_refl: "rx x x"
    and ay_trans: "ry x y \<Longrightarrow> ry y z \<Longrightarrow> ry x z" and ay_refl: "ry x x"
    and ax_ay: "rx x y \<Longrightarrow> ry x y"

context ba_ent begin
lemma rx_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" by (rule ax_trans[OF ba_ent_axiom])
lemma rx_refl [cong "rx"]: "rx x x" by (rule ax_refl[OF ba_ent_axiom])
lemma ry_trans [trans]: "ry x y \<Longrightarrow> ry y z \<Longrightarrow> ry x z" by (rule ay_trans[OF ba_ent_axiom])
lemma ry_refl [cong "ry"]: "ry x x" by (rule ay_refl[OF ba_ent_axiom])
lemma xy [cong entailment "ry"]: "rx x y \<Longrightarrow> ry x y" by (rule ax_ay[OF ba_ent_axiom])
ML \<open>val _ = \<^assert> (BA.entailment_rule (Context.Proof \<^context>) @{thm xy})\<close>
end

ML \<open>val _ = \<^assert> (BA.entailment_rule (Context.Theory \<^theory>) @{thm ba_ent.xy})\<close>


section \<open>BA7: facts that are arguments\<close>

text \<open>A fact that is an argument leaves as a fact that exists already: with no hyps as it is,
  with the assumption of the block that assumption made a premise once.  The block's next
  command and the theory record the same, on a lemma and on declare.\<close>

context ba_args begin

lemma args_on_lemma
  [recorded_fact TrueI, recorded_fact ba_args_axiom, recorded_fact rx_refl0]: True ..
ML \<open>
  val _ =
    let val thy = Proof_Context.theory_of \<^context> in
      [Context.Proof \<^context>, BA.theory_of \<^context>] |> List.app (fn context =>
        (case BA.latest 3 context of
          [true_prop, axiom, refl0] =>
            (HA.check (HA.show_term thy true_prop) "True";
             HA.check (HA.show_term thy axiom) "ba_args ?\<S> \<Longrightarrow> ba_args ?\<S>";
             \<^assert> (refl0 aconv Thm.prop_of @{thm rx_refl0}))
        | _ => error "BA7: fewer than three records"))
    end;
\<close>

declare rx_refl0 [recorded_fact TrueI, recorded_fact ba_args_axiom]
ML \<open>
  val _ =
    let val thy = Proof_Context.theory_of \<^context> in
      [Context.Proof \<^context>, BA.theory_of \<^context>] |> List.app (fn context =>
        (case BA.latest 2 context of
          [true_prop, axiom] =>
            (HA.check (HA.show_term thy true_prop) "True";
             HA.check (HA.show_term thy axiom) "ba_args ?\<S> \<Longrightarrow> ba_args ?\<S>")
        | _ => error "BA7: fewer than two records"))
    end;
\<close>

end


section \<open>BA8: declare on a fact taken by its name\<close>

text \<open>The local form taken first, or the structure written as a schematic variable: accepted,
  and the relation registered in the block and in the theory.  The short name alone is refused
  at the first execution, which Pure runs before the package is called.\<close>

concept 'a ba_local = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes ax_trans: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" and ax_refl: "rx x x"
concept 'a ba_written = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes ax_trans: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" and ax_refl: "rx x x"

context ba_local begin
lemma rx_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" by (rule ax_trans[OF ba_local_axiom])
lemma rx_refl0: "rx x x" by (rule ax_refl[OF ba_local_axiom])
declare rx_refl0 [of_concept _, cong "rx"]
ML \<open>val _ = \<^assert> (HA.registered_in \<^context> "rx a b")\<close>
end

context ba_written begin
lemma rx_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" by (rule ax_trans[OF ba_written_axiom])
lemma rx_refl0: "rx x x" by (rule ax_refl[OF ba_written_axiom])
declare rx_refl0 [cong "ba_written.rx ?\<S>"]
ML \<open>val _ = \<^assert> (HA.registered_in \<^context> "rx a b")\<close>
end

ML \<open>
  val _ =
    List.app (fn c => \<^assert> (HA.registered \<^theory> (HA.statement c)))
      ["ba_local", "ba_written"];
  val _ =
    HA.check (run_in \<^theory> "context ba_args begin\ndeclare rx_refl0 [cong \"rx\"]\nend")
      ("This rule is about the relation \"rx\<^bsub>\<S>'\<^esub>\", not about the relation \"rx\":\n" ^
        "ba_args \<S>' \<Longrightarrow> rx\<^bsub>\<S>'\<^esub> x x");
\<close>


section \<open>BA9: bundles\<close>

text \<open>(a) What the morphism of a declaration makes of the structure: under the mark of
  declaring again, which a bundle that is defined has, a schematic variable in the theory, at
  the target context and at the working context; without the mark, the standard morphism to
  each: a schematic variable in the theory, the fixed structure at both levels.\<close>

context ba_args begin
local_setup \<open>fn lthy =>
  (\<^assert> (forall BA.schematic (BA.recorded_at (BA.record_structure true lthy)));
   \<^assert>
    (case BA.recorded_at (BA.record_structure false lthy) of
      [in_theory, at_target, at_working] =>
        BA.schematic in_theory andalso BA.fixed at_target andalso BA.fixed at_working
    | _ => false);
   lthy)\<close>
end

text \<open>(b) A bundle defined in a block: included in a proof of the defining block and of the
  block opened again, it registers the relation, and records the same term.\<close>

concept 'a ba_bundle = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes ax_trans: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" and ax_refl: "rx x x"

context ba_bundle begin
lemma rx_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" by (rule ax_trans[OF ba_bundle_axiom])
lemma rx_refl0: "rx x x" by (rule ax_refl[OF ba_bundle_axiom])
bundle b = rx_refl0 [OF ba_bundle_axiom, recorded_pattern "rx", cong "rx"]
lemma True
  including b
  ML_val \<open>BA.included \<^const_name>\<open>ba_bundle\<close> @{thm rx_refl0} \<^context>\<close>
  ..
end

context ba_bundle begin
lemma True
  including b
  ML_val \<open>BA.included \<^const_name>\<open>ba_bundle\<close> @{thm rx_refl0} \<^context>\<close>
  ..
end

text \<open>(c) unbundle in the defining block: the relation is registered in the block and in the
  theory.\<close>

concept 'a ba_unbundle = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes ax_trans: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" and ax_refl: "rx x x"

context ba_unbundle begin
lemma rx_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z"
  by (rule ax_trans[OF ba_unbundle_axiom])
lemma rx_refl0: "rx x x" by (rule ax_refl[OF ba_unbundle_axiom])
bundle b = rx_refl0 [OF ba_unbundle_axiom, cong "rx"]
unbundle b
ML \<open>
  val _ = \<^assert> (HA.registered_in \<^context> "rx a b");
  val _ =
    \<^assert> (HA.registered (Proof_Context.theory_of \<^context>) (HA.statement "ba_unbundle"));
\<close>
end

text \<open>(d) open_bundle in a block: the relation is registered in the defining block's next
  command, in the theory, and where the bundle is included in the block opened again.\<close>

concept 'a ba_open = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes ax_trans: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" and ax_refl: "rx x x"

context ba_open begin
lemma rx_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" by (rule ax_trans[OF ba_open_axiom])
lemma rx_refl0: "rx x x" by (rule ax_refl[OF ba_open_axiom])
open_bundle b2 = rx_refl0 [OF ba_open_axiom, cong "rx"]
ML \<open>val _ = \<^assert> (HA.registered_in \<^context> "rx a b")\<close>
end

ML \<open>val _ = \<^assert> (HA.registered \<^theory> (HA.statement "ba_open"))\<close>

context ba_open begin
lemma True
  including b2
  ML_val \<open>\<^assert> (HA.registered_in \<^context> "rx a b")\<close>
  ..
end


section \<open>BA10: the context of an instance with a parameter\<close>

text \<open>The short name of the field: accepted; the term recorded has the parameter as a
  schematic variable; the relation is registered in the context and in the theory.\<close>

concept 'a ba_inst = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes ax_trans: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z" and ax_refl: "rx x x"

concept_instance inst_mod: ba_inst
  where carrier = "UNIV :: nat set" (transparent)  rx = "\<lambda>x y. x mod n = y mod n" (transparent)
  for n :: nat
  done

ML \<open>
  (*the field rx at the instance on its parameter, a schematic variable*)
  fun at_parameter (Const (c, _) $ (Const _ $ Var (("n", _), _))) = c = \<^const_name>\<open>ba_inst.rx\<close>
    | at_parameter _ = false;
\<close>

context inst_mod begin
lemma q_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z"
  by (rule ba_inst.ax_trans[OF inst_mod_axiom])
lemma q_refl [recorded_pattern "rx", cong "rx"]: "rx x x"
  by (rule ba_inst.ax_refl[OF inst_mod_axiom])
ML \<open>
  val _ = \<^assert> (at_parameter (hd (Recorded.get (Context.Proof \<^context>))));
  val _ = \<^assert> (HA.registered_in \<^context> "rx a b");
\<close>
end

ML \<open>
  val _ = \<^assert> (at_parameter (hd (Recorded.get (Context.Theory \<^theory>))));
  val _ = \<^assert> (HA.registered \<^theory> "ba_inst.rx (inst_mod m) (a :: nat) b");
\<close>


section \<open>BA11: the consumes of a rule with case names\<close>

text \<open>A rule that the block stores with case names and without consumes gets the consumes that
  the methods read for it, the assumption of the block in front counted: Isabelle's reading of
  the tags (Rule_Cases.get) and the methods' (Rule_Cases.concept_get) give the same cases (the
  owner, 2026-12-25).  So for a lemma, the facts of fun, a fact declared again, a lemma
  (in C) and an assumption of the header.  A rule with consumes keeps the count of its
  attribute; a rule without tags, and one without a concept premise, get none.  A cases pred
  declared later on a rule stored with case names and without consumes keeps these consumes,
  though its default would also consume the first own premise; to consume it, write consumes 1
  in the block, or cases pred in the lemma's own attributes.\<close>

concept 'a ba_cases = carrier :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + e :: 'a
  + assumes e_in: "e \<in> carrier"
    and split_ax [case_names is_e not_e]: "(x = e \<Longrightarrow> P) \<Longrightarrow> (x \<noteq> e \<Longrightarrow> P) \<Longrightarrow> P"

lemma ba_plain_split [case_names a b]: "(x = y \<Longrightarrow> P) \<Longrightarrow> (x \<noteq> y \<Longrightarrow> P) \<Longrightarrow> P"
  by blast

context ba_cases begin
lemma split0 [case_names is_e not_e]: "(x = e \<Longrightarrow> P) \<Longrightarrow> (x \<noteq> e \<Longrightarrow> P) \<Longrightarrow> P"
  by blast
lemma memC [consumes 1, case_names in_carrier]:
  "x \<in> carrier \<Longrightarrow> (x \<in> carrier \<Longrightarrow> P) \<Longrightarrow> P" by blast
lemma notag: "(x = e \<Longrightarrow> P) \<Longrightarrow> (x \<noteq> e \<Longrightarrow> P) \<Longrightarrow> P" by blast
fun dbl :: "nat \<Rightarrow> 'a \<Rightarrow> 'a" where
  "dbl 0 x = x" | "dbl (Suc n) x = op (dbl n x) (dbl n x)"
inductive pw :: "'a \<Rightarrow> bool" where base: "pw e" | step: "pw x \<Longrightarrow> pw (op x x)"
lemmas split1 = split0
lemmas notag_cased = notag [case_names a b]
lemmas hyp_cased = split0 [OF ba_cases_axiom, case_names c d]
lemmas plain_again = ba_plain_split
lemma mem_named [case_names same]: "x \<in> carrier \<Longrightarrow> (x = x \<Longrightarrow> P) \<Longrightarrow> P" by blast
lemma mem_unnamed: "x \<in> carrier \<Longrightarrow> (x = x \<Longrightarrow> P) \<Longrightarrow> P" by blast
end

lemma (in ba_cases) split_in [case_names p q]: "(x = e \<Longrightarrow> P) \<Longrightarrow> (x \<noteq> e \<Longrightarrow> P) \<Longrightarrow> P"
  by blast

lemmas mem_named_pred [cases pred: Set.member] = ba_cases.mem_named
lemmas mem_unnamed_pred [cases pred: Set.member] = ba_cases.mem_unnamed

ML \<open>
local

val ctxt = \<^context>;
fun tagged tag th = AList.defined (op =) (Thm.get_tags th) tag;

(*the case names and the consumes of a stored rule as Rule_Cases.get reads them, which
  Rule_Cases.concept_get must read too*)
fun check name expected =
  let
    val th = Proof_Context.get_thm ctxt ("ba_cases." ^ name);
    val (cases, n) = Rule_Cases.get th;
    val {cases = cases', consumes = k, ...} = Rule_Cases.concept_get ctxt th;
    val actual = (map (#1 o #1) cases, n);
  in
    if cases <> cases' orelse n <> k then
      error (name ^ ": Rule_Cases.get reads " ^ \<^make_string> actual ^
        ", Rule_Cases.concept_get " ^ \<^make_string> (map (#1 o #1) cases', k))
    else if actual <> expected then error (name ^ ": " ^ \<^make_string> actual)
    else th
  end;

in

val _ =
  [("split0", ["is_e", "not_e"]), ("dbl.induct", ["1", "2"]), ("dbl.cases", ["1", "2"]),
   ("split1", ["is_e", "not_e"]), ("notag_cased", ["a", "b"]), ("hyp_cased", ["c", "d"]),
   ("split_in", ["p", "q"]), ("split_ax", ["is_e", "not_e"])]
  |> List.app (fn (name, names) => \<^assert> (tagged "consumes" (check name (names, 1))));
val _ = check "memC" (["in_carrier"], 2);
val _ = check "pw.cases" (["base", "step"], 2);
val _ =
  \<^assert> (not (tagged "consumes" (check "plain_again" (["a", "b"], 0))));
val _ =
  let val th = Proof_Context.get_thm ctxt "ba_cases.notag"
  in \<^assert> (not (tagged "consumes" th) andalso not (tagged "case_names" th)) end;
val _ =
  \<^assert> (map (Rule_Cases.get_consumes o Proof_Context.get_thm ctxt)
    ["mem_named_pred", "mem_unnamed_pred"] = [1, 2]);

end
\<close>

context ba_cases begin
lemma "x = e \<or> x \<noteq> e"
  using ba_cases_axiom
proof (cases rule: split0 [where x = x])
  case is_e
  then show ?thesis by simp
next
  case not_e
  then show ?thesis by simp
qed

lemma "dbl n x = dbl n x"
  using ba_cases_axiom
proof (induct n x rule: dbl.induct)
  case (1 x)
  show ?case ..
next
  case (2 n x)
  show ?case ..
qed
end

end
