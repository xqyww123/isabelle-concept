theory Declaration_Test
  imports Concept.Concept
begin

text \<open>One symbol or short name, one meaning on one type: the check at declarations (notation
  plan 6.16; texts in 10.1 "声明处被拒绝的绑定").  Every failed check fails the build.\<close>

ML \<open>
fun check name b = if b then () else error ("Declaration_Test: failed: " ^ name);

(*the message of the error raised by the command text in the theory thy*)
fun refusal thy text =
  (case Exn.result (fn () =>
      fold Toplevel.command_exception (Outer_Syntax.parse_text thy (K {skip_theory = false, theory = thy}) Position.none text)
        (Toplevel.make_state (SOME (Context.Theory thy)))) () of
    Exn.Res _ => NONE
  | Exn.Exn exn =>
      SOME (Protocol_Message.clean_output (Runtime.exn_message exn)
        |> split_lines |> filter_out (String.isPrefix "At command") |> cat_lines));

val messages_file = \<^master_dir> + \<^path>\<open>declaration_test.out\<close>;
val _ = File.write messages_file "";
fun keep label msg = File.append messages_file ("== " ^ label ^ "\n" ^ the_default "(none)" msg ^ "\n\n");
\<close>

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
concept 'a group = "'a monoid" + gi :: "'a \<Rightarrow> 'a"
  + assumes gi_closed: "x \<in> carrier \<Longrightarrow> gi x \<in> carrier"
concept 'a comm_group = "'a group" + assumes comm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"
concept 'a nil_group = "'a group" + assumes nil: "True"

context group
begin
definition center where "center = {x \<in> carrier. \<forall>y \<in> carrier. mult x y = mult y x}"
end

context comm_group
begin
definition cmult (infixl \<open>\<odot>\<close> 70) where "cmult x y = mult y x"
end

context nil_group
begin
definition rank where "rank = card carrier"
end

ML \<open>
val thy = \<^theory>;

(*a concept that shares its type defines again a name it inherits*)
val m1 = refusal thy "context comm_group begin definition center where \"center = carrier\" end";
val _ = keep "inherited name" m1;
val _ = check "inherited name" (m1 = SOME (cat_lines
  ["The name \"center\" is already bound to \"group.center\" in concept \"group\"",
   "Concept \"comm_group\" inherits this name and cannot define it again",
   "Please use a different name"]));

(*it may define what it does not inherit, and bind a symbol to a new term*)
val _ = check "a new name" (is_none (refusal thy "context comm_group begin definition sq where \"sq x = mult x x\" end"));

(*another concept on the same type binds a name to another term*)
val m2 = refusal thy "context comm_group begin definition rank where \"rank = (0::nat)\" end";
val _ = keep "another concept on the type" m2;
val _ = check "another concept on the type" (m2 = SOME (cat_lines
  ["The name \"rank\" is already bound to \"nil_group.rank\" in concept \"nil_group\"",
   "Concept \"comm_group\" has the same type \"'a group\" and cannot bind it to another term",
   "Please use a different name"]));

(*the owner of the type binds a name that a concept sharing its type has already*)
val m3 = refusal thy "context group begin definition cmult where \"cmult x y = mult x y\" end";
val _ = keep "owner after a refinement" m3;
val _ = check "owner after a refinement" (m3 = SOME (cat_lines
  ["The name \"cmult\" is already bound to \"comm_group.cmult\" in concept \"comm_group\"",
   "Concept \"comm_group\" inherits from \"group\" and would then have two meanings for it",
   "Please use a different name"]));

(*a refinement binds an inherited symbol at an instance of its type, the concept's arguments
  counting as variables (6.16 invariant 1: "nat ⇒ nat ⇒ nat" on 'a group, refused)*)
val m4 = refusal thy
  "concept 'a cg2 = \"'a comm_group\" + assumes cg2_triv: \"True\"\n\
  \context cg2 begin definition nop :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" (infixl \<open>\<odot>\<close> 70) where \"nop x y = x\" end";
val _ = keep "an inherited symbol at an instance of its type" m4;
val _ = check "an inherited symbol at an instance of its type"
  (case m4 of SOME m => String.isPrefix "The notation \"\<odot>\" is already bound to \"comm_group.cmult\"" m | NONE => false);

(*a type above binds a name that a refinement below has: the refinement would get it too
  (marks plan 6.4 item 3)*)
val m5 = refusal thy "context monoid begin definition cmult where \"cmult x y = mult x y\" end";
val _ = keep "a type above after a refinement" m5;
val _ = check "a type above after a refinement"
  (case m5 of SOME m => String.isSubstring "inherits from \"monoid\"" m | NONE => false);

(*a concept that owns its type may bind again what comes from above*)
val _ = check "the owner overrides" (is_none (refusal thy
  "context group begin definition one' where \"one' = one\" end"));

(*a view with a qualifier gives the concept a type of its own: it may name the qualifier as a
  name from above*)
val _ = check "a qualifier named as an inherited name"
  (is_none (refusal thy "concept 'a dq = \"'a group\" + center: \"'a monoid\""));
\<close>

text \<open>A refinement on an instance of its owner's type: the inherited entry is compared as the
  refinement gets it, at the refinement's type arguments (6.16 invariant 1), in both orders of
  declaration.\<close>

concept 'a dm = de :: 'a + assumes dm_triv: "True"
concept dnat = "nat dm" + assumes dnat_triv: "True"

ML \<open>
val thy = \<^theory>;
val dm_op =
  "context dm begin definition dop :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \<open>\<boxplus>\<close> 65) where \"dop x y = de\" end\n";
val dnat_set =
  "context dnat begin definition dsop :: \"nat set \<Rightarrow> nat set \<Rightarrow> nat set\" (infixl \<open>\<boxplus>\<close> 65) \
  \where \"dsop A B = A\" end\n";
val dnat_nat =
  "context dnat begin definition dnop :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" (infixl \<open>\<boxplus>\<close> 65) \
  \where \"dnop x y = x\" end\n";
val _ = check "a symbol at a type no structure shares with the inherited one, the refinement second"
  (is_none (refusal thy (dm_op ^ dnat_set)));
val _ = check "the same, the owner second" (is_none (refusal thy (dnat_set ^ dm_op)));
val m7 = refusal thy (dm_op ^ dnat_nat);
val _ = keep "the inherited symbol at the refinement's arguments, the refinement second" m7;
val _ = check "the inherited symbol at the refinement's arguments, the refinement second"
  (case m7 of
    SOME m => String.isSubstring "Concept \"dnat\" inherits this notation" m
  | NONE => false);
val m8 = refusal thy (dnat_nat ^ dm_op);
val _ = keep "the same, the owner second" m8;
val _ = check "the same, the owner second"
  (case m8 of
    SOME m => String.isSubstring "Concept \"dnat\" inherits from \"dm\"" m
  | NONE => false);
\<close>

text \<open>A refinement that gets a symbol through its parent's view with a qualifier, in both orders
  of declaration (marks plan 6.4 item 3: every route).\<close>

concept 'a dord = dle :: "'a \<Rightarrow> 'a \<Rightarrow> bool" + assumes dord_triv: "True"
concept 'a dog = "'a group" + dv: "'a dord" + assumes dog_triv: "True"
concept 'a dog2 = "'a dog" + assumes dog2_triv: "True"

ML \<open>
val thy = \<^theory>;
val dord_rel =
  "context dord begin definition drel :: \"'a \<Rightarrow> 'a \<Rightarrow> bool\" (infix \<open>\<sqsubseteq>\<close> 50) \
  \where \"drel x y = dle x y\" end\n";
val dog_rel =
  "context dog2 begin definition drel2 :: \"'a \<Rightarrow> 'a \<Rightarrow> bool\" (infix \<open>\<sqsubseteq>\<close> 50) \
  \where \"drel2 x y = True\" end\n";
val m9 = refusal thy (dord_rel ^ dog_rel);
val _ = keep "a symbol through a view, the concept below second" m9;
val _ = check "a symbol through a view, the concept below second"
  (case m9 of
    SOME m =>
      String.isSubstring "Concept \"dog2\" inherits this notation" m andalso
      not (String.isSubstring "not even" m)
  | NONE => false);
val m10 = refusal thy (dog_rel ^ dord_rel);
val _ = keep "a symbol through a view, the concept of the view second" m10;
val _ = check "a symbol through a view, the concept of the view second"
  (case m10 of SOME m => String.isSubstring "Concept \"dog2\" inherits from \"dord\"" m | NONE => false);
\<close>

text \<open>A name that no concept on the type of the structure provides, but the concept of a component
  with a qualifier does: the second line of R2.2 (12.2) names the component, and the structure it
  suggests reads.\<close>

ML \<open>
val ([_], with_G) = Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a dog\<close>, NoSyn)] \<^context>;
val m11 =
  (case Exn.result (fn () => Syntax.read_term with_G "dle\<^bsub>G\<^esub> x") () of
    Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn))
  | Exn.Res _ => NONE);
val _ = keep "a name of a component" m11;
val _ = check ("a name of a component: " ^ the_default "(none)" m11)
  (m11 = SOME (cat_lines
    ["The name \"dle\<^bsub>G\<^esub>\" cannot be resolved: no concept with the type \"'a dog\" of \"G\" provides \"dle\"",
     "\"dle\" is a name of the component \"dv\" of \"G\"; please write the structure: \"dle\<^bsub>dv\<^bsub>G\<^esub>\<^esub>\""]));
val _ = check "the suggested structure reads"
  (can (Syntax.read_term with_G) "dle\<^bsub>dv\<^bsub>G\<^esub>\<^esub> x");
\<close>

text \<open>The same for a component that the concept of the structure gets along its major chain.\<close>

concept 'a dog3 = "'a dog" + dl3 :: 'a + assumes dog3_triv: "True"

ML \<open>
val ([_], with_G3) = Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a dog3\<close>, NoSyn)] \<^context>;
val m12 =
  (case Exn.result (fn () => Syntax.read_term with_G3 "dle\<^bsub>G\<^esub> x") () of
    Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn))
  | Exn.Res _ => NONE);
val _ = check ("a name of an inherited component: " ^ the_default "(none)" m12)
  (m12 = SOME (cat_lines
    ["The name \"dle\<^bsub>G\<^esub>\" cannot be resolved: no concept with the type \"'a dog3\" of \"G\" provides \"dle\"",
     "\"dle\" is a name of the component \"dv\" of \"G\"; please write the structure: \"dle\<^bsub>dv\<^bsub>G\<^esub>\<^esub>\""]));
val _ = check "the suggested structure reads for the inherited component"
  (can (Syntax.read_term with_G3) "dle\<^bsub>dv\<^bsub>G\<^esub>\<^esub> x");
\<close>

text \<open>Two concepts on one type whose type arguments have different names (6.16 invariant 2: the
  two entries compared as functions of their structures).\<close>

concept 'a dcg = "'a group" + assumes dcg_triv: "True"
concept 'b dng = "'b group" + assumes dng_triv: "True"

context dcg
begin
definition dm1 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<circledcirc>\<close> 70) where "dm1 x y = x"
end

ML \<open>
val m11 = refusal \<^theory>
  "context dng begin definition dm2 :: \"'b \<Rightarrow> 'b \<Rightarrow> 'b\" (infixl \<open>\<circledcirc>\<close> 70) \
  \where \"dm2 x y = y\" end";
val _ = keep "two concepts on one type, their arguments named differently" m11;
val _ = check "two concepts on one type, their arguments named differently"
  (case m11 of SOME m => String.isSubstring "Concept \"dng\" has the same type" m | NONE => false);
\<close>

text \<open>An inherited entry with a type variable of its own, which is schematic in the table.\<close>

concept 'a dga = "'a group" + assumes dga_triv: "True"

context dga
begin
definition dact :: "'b \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<circledast>\<close> 70) where "dact c x = x"
end

concept 'a dga2 = "'a dga" + assumes dga2_triv: "True"

ML \<open>
val m12 = refusal \<^theory>
  "context dga2 begin definition dact2 :: \"nat \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \<open>\<circledast>\<close> 70) \
  \where \"dact2 c x = x\" end";
val _ = keep "an inherited entry with a type variable of its own" m12;
val _ = check "an inherited entry with a type variable of its own"
  (case m12 of
    SOME m =>
      String.isPrefix "The notation \"\<circledast>\" is already bound to \"dga.dact\" in concept \"dga\"" m andalso
      String.isSubstring "not even at the type" m
  | NONE => false);
\<close>

text \<open>6.16 item 1 compares on the refinement's own structure: its type parameters are shared and
  may take any type; the new entry's own type variables stay fixed, and no parameter takes them.\<close>

concept 'a ds = dse :: 'a + assumes ds_triv: "True"
concept 'a ds2 = "'a ds" + assumes ds2_triv: "True"

ML \<open>
val thy = \<^theory>;
val ds_op =
  "context ds begin definition dsop :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \<open>\<boxplus>\<close> 65) \
  \where \"dsop x y = dse\" end\n";
fun ds2 name T =
  "context ds2 begin definition " ^ name ^ " :: \"" ^ T ^ "\" (infixl \<open>\<boxplus>\<close> 65) \
  \where \"" ^ name ^ " x y = y\" end\n";
fun accepted_both label text =
  (check (label ^ ", the refinement second") (is_none (refusal thy (ds_op ^ text)));
   check (label ^ ", the refinement first") (is_none (refusal thy (text ^ ds_op))));
val _ = accepted_both "no structure where both types are the same"
  (ds2 "ds2set" "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set");
val _ = accepted_both "a scalar action: the parameter would take the entry's own variable"
  (ds2 "ds2act" "'b \<Rightarrow> 'a \<Rightarrow> 'a");
val _ = accepted_both "the parameter would take a type with the entry's own variable"
  (ds2 "ds2list" "'b list \<Rightarrow> 'b list \<Rightarrow> 'b list");
val ds2_nat = ds2 "ds2nat" "nat \<Rightarrow> nat \<Rightarrow> nat";
val m13 = refusal thy (ds_op ^ ds2_nat);
val _ = keep "the parameter at nat, the refinement second" m13;
val _ = check "the parameter at nat, the refinement second"
  (case m13 of SOME m => String.isSubstring "Concept \"ds2\" inherits this notation" m | NONE => false);
val m14 = refusal thy (ds2_nat ^ ds_op);
val _ = keep "the parameter at nat, the refinement first" m14;
val _ = check "the parameter at nat, the refinement first"
  (case m14 of SOME m => String.isSubstring "Concept \"ds2\" inherits from \"ds\"" m | NONE => false);
\<close>

text \<open>The tables are computed again after a declaration that gives a concept no entry of its own
  (6.3.1): one concept declared with two parents on one theory.\<close>

ML \<open>
val thy = \<^theory>;
fun extended thy text =
  fold Toplevel.command_exception
    (Outer_Syntax.parse_text thy (K {skip_theory = false, theory = thy}) Position.none text)
    (Toplevel.make_state (SOME (Context.Theory thy)))
  |> Toplevel.theory_of;
fun reads_in thy s e =
  let val ([_], ctxt) =
    Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a group\<close>, NoSyn)] (Proof_Context.init_global thy)
  in Syntax.read_term ctxt s aconv Syntax.read_term ctxt e end;
val thy1 = extended thy "concept 'a dr = \"'a group\" + assumes dr_triv: \"True\"";
val _ = check "a refinement of group without entries of its own"
  (reads_in thy1 "center\<^bsub>dr G\<^esub>" "group.center G");
val thy2 = extended thy "concept 'a dr = \"'a nil_group\" + assumes dr_triv: \"True\"";
val _ = check "the same concept, a refinement of nil_group, on the same theory"
  (reads_in thy2 "rank\<^bsub>dr G\<^esub>" "nil_group.rank G");
\<close>

text \<open>A name that a concept declares twice in one theory is refused (6.11; the text in 10.1):
  another constant of the block with the same short name, by a qualified binding as packages
  give.\<close>

ML \<open>
val twice = refusal \<^theory>
  ("context group begin local_setup \<open>fn lthy => snd (Local_Theory.define " ^
   "((Binding.qualify true \"q\" (Binding.name \"center\"), NoSyn), " ^
   "(Binding.empty_atts, Syntax.read_term lthy \"{} :: 'a set\")) lthy)\<close> end")
  |> Option.map (cat_lines o filter_out (fn l => l = "") o split_lines);
val _ = keep "a name declared twice in one theory" twice;
val _ = check ("a name declared twice in one theory, got " ^ the_default "(none)" twice)
  (twice = SOME (cat_lines
    ["The name \"center\" is already bound to \"group.center\" in concept \"group\"",
     "Please use a different name"]));
(*a qualifier that is not mandatory, as a datatype's: the earlier constant is hidden by the new one*)
val hidden = refusal \<^theory>
  ("context group begin local_setup \<open>fn lthy => snd (Local_Theory.define " ^
   "((Binding.qualify false \"q\" (Binding.name \"center\"), NoSyn), " ^
   "(Binding.empty_atts, Syntax.read_term lthy \"{} :: 'a set\")) lthy)\<close> end")
  |> Option.map (cat_lines o filter_out (fn l => l = "") o split_lines);
val _ = check ("a name declared twice, the earlier one hidden, got " ^ the_default "(none)" hidden)
  (hidden = SOME (cat_lines
    ["The name \"center\" is already bound to \"Declaration_Test.group.center\" in concept \"group\"",
     "Please use a different name"]));
\<close>

end
