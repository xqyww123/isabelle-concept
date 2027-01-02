theory Forward_Format_Test
  imports Methods_Test
begin

text \<open>The attribute forward_format: the concept premises of a rule, those of its block among
  them, behind the own premises that the rule consumes; in the last section, the copies and notes
  that the import makes of rules with it.  The checks use the fixtures of Methods_Test and are
  written to its methods_test.out.\<close>

ML \<open>
  fun consumes_tag th = AList.lookup (op =) (Thm.get_tags th) "consumes";

  fun same_order ts us = eq_list (op aconv) (ts, us);

  (*order: for each premise of the rule its position in th0, the same rule without the attribute;
    consumes: the tag; positions: the concept premises*)
  fun check_moved ctxt name th0 th {order, consumes, positions} =
    let
      val prems0 = Thm.prems_of th0;
      val order' = map (fn P => find_index (fn Q => P aconv Q) prems0 + 1) (Thm.prems_of th);
      val consumes' = consumes_tag th;
      val positions' = Concept.concept_positions ctxt th;
      val ints = space_implode " " o map string_of_int;
    in
      check (name ^ ": premises " ^ ints order' ^ ", consumes " ^ the_default "none" consumes' ^
          ", concept premises at " ^ ints positions')
        (order' = order andalso consumes' = consumes andalso positions' = positions andalso
          Thm.concl_of th aconv Thm.concl_of th0 andalso Rule_Cases.is_forward_format th)
    end;

  (*the values of a rule for the methods*)
  fun check_get ctxt name th {positions, consumes, own_consumes, cases} =
    let val got = Rule_Cases.concept_get ctxt th in
      check ("concept_get " ^ name ^ ": positions " ^
          space_implode " " (map string_of_int (#positions got)) ^
          ", consumes " ^ string_of_int (#consumes got) ^
          ", own_consumes " ^ string_of_int (#own_consumes got) ^
          ", cases " ^ space_implode " " (map (#1 o #1) (#cases got)))
        (#positions got = positions andalso #consumes got = consumes andalso
          #own_consumes got = own_consumes andalso map (#1 o #1) (#cases got) = cases)
    end;

  (*the consumes that the attribute consumes n stores on the rule*)
  fun stored_consumes ctxt n th =
    Rule_Cases.get_consumes
      (#1 (Thm.apply_attribute (Rule_Cases.consumes n) th (Context.Proof ctxt)));

  fun check_consumes ctxt name th pairs =
    let val got = map (fn (n, _) => (n, stored_consumes ctxt n th)) pairs in
      check ("consumes on " ^ name ^ ": " ^ commas (map (fn (n, k) =>
          string_of_int n ^ " stores " ^ string_of_int k) got))
        (got = pairs)
    end;

  (*the method on the goal with the rule n and its facts, and with the rule f and its facts: the
    same subgoals and the same cases*)
  fun check_same ctxt name method (n, facts_n) (f, facts_f) goal =
    let
      val st_n = run ctxt facts_n (method ^ " " ^ n) [goal];
      val st_f = run ctxt facts_f (method ^ " " ^ f) [goal];
    in
      check (name ^ ": the subgoals and cases of the unmoved rule")
        (same_order (subgoals st_n) (subgoals st_f) andalso case_names st_n = case_names st_f)
    end;

  (*the theorems that the attribute seen was given*)
  structure Seen = Generic_Data
  (
    type T = thm list;
    val empty = [];
    val merge = Library.merge Thm.eq_thm_prop;
  );
\<close>

attribute_setup seen = \<open>Scan.succeed (Thm.declaration_attribute (Seen.map o cons))\<close>


section \<open>Rules of the block of a concept\<close>

text \<open>Each rule without the attribute (n) and with it (f).\<close>

context mon
begin

lemma nD: "x \<in> car \<Longrightarrow> op x x \<in> car"
  by (rule closed[OF mon_axiom])
lemma fD [forward_format, dest?]: "x \<in> car \<Longrightarrow> op x x \<in> car"
  by (rule closed[OF mon_axiom])

lemma nS: "x \<in> car \<Longrightarrow> (op x x \<in> car) = True"
  by (simp add: nD[OF mon_axiom])
lemma fS [forward_format]: "x \<in> car \<Longrightarrow> (op x x \<in> car) = True"
  by (simp add: nD[OF mon_axiom])

lemma nsym: "x = op e y \<Longrightarrow> op e y = x"
  by simp
lemma fsym [forward_format, sym]: "x = op e y \<Longrightarrow> op e y = x"
  by simp

lemma ntrans: "x = op e y \<Longrightarrow> y = z \<Longrightarrow> x = op e z"
  by simp
lemma ftrans [forward_format, trans]: "x = op e y \<Longrightarrow> y = z \<Longrightarrow> x = op e z"
  by simp

lemma nE: "x \<in> car \<Longrightarrow> (op x x \<in> car \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: nD[OF mon_axiom])
lemma fE [forward_format, elim?]: "x \<in> car \<Longrightarrow> (op x x \<in> car \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: nD[OF mon_axiom])

lemma nC [consumes 1, case_names sq other]:
  "x \<in> car \<Longrightarrow> (op x x \<in> car \<Longrightarrow> P) \<Longrightarrow> (x = e \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: nD[OF mon_axiom])
lemma fC [consumes 1, case_names sq other, forward_format]:
  "x \<in> car \<Longrightarrow> (op x x \<in> car \<Longrightarrow> P) \<Longrightarrow> (x = e \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: nD[OF mon_axiom])

lemma nO: assumes "x \<in> car" obtains (sq) "op x x \<in> car" | (other) "x = e"
  using assms by (blast intro: nD[OF mon_axiom])
lemma fO [forward_format]: assumes "x \<in> car" obtains (sq) "op x x \<in> car" | (other) "x = e"
  using assms by (blast intro: nD[OF mon_axiom])

lemma nC2 [consumes 2, case_names both]:
  "x \<in> car \<Longrightarrow> y \<in> car \<Longrightarrow> (op x y \<in> car \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: closed[OF mon_axiom])
lemma fC2 [consumes 2, case_names both, forward_format]:
  "x \<in> car \<Longrightarrow> y \<in> car \<Longrightarrow> (op x y \<in> car \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: closed[OF mon_axiom])

lemma nsplit [case_names is_e not_e]: "(x = e \<Longrightarrow> P) \<Longrightarrow> (x \<noteq> e \<Longrightarrow> P) \<Longrightarrow> P"
  by blast
lemma fsplit [case_names is_e not_e, forward_format]: "(x = e \<Longrightarrow> P) \<Longrightarrow> (x \<noteq> e \<Longrightarrow> P) \<Longrightarrow> P"
  by blast

lemma nO0: obtains x where "x \<in> car"
  using e_in[OF mon_axiom] by blast
lemma fO0 [forward_format]: obtains x where "x \<in> car"
  using e_in[OF mon_axiom] by blast

lemma nH: "mon T \<Longrightarrow> x \<in> car \<Longrightarrow> y \<in> mon.car T \<Longrightarrow> op x x \<in> car"
  by (rule nD[OF mon_axiom])
lemma fH [forward_format]: "mon T \<Longrightarrow> x \<in> car \<Longrightarrow> y \<in> mon.car T \<Longrightarrow> op x x \<in> car"
  by (rule nD[OF mon_axiom])

lemma nO1: assumes "mon T" obtains x where "x \<in> mon.car T"
  using e_in[OF assms] by blast
lemma fO1 [forward_format]: assumes "mon T" obtains x where "x \<in> mon.car T"
  using e_in[OF assms] by blast

lemma nN: "e \<in> car"
  by (rule e_in[OF mon_axiom])
lemma fN [forward_format]: "e \<in> car"
  by (rule e_in[OF mon_axiom])

lemmas pw_cases_f = pw.cases[forward_format]
lemmas pw_induct_f = pw.induct[forward_format]
lemmas inf_coinduct_f = inf.coinduct[forward_format]
lemmas pf_elims_f = pf.elims[forward_format]
lemmas pf_cases_f = pf.cases[forward_format]
lemmas pf_induct_f = pf.induct[forward_format]
lemmas pw_opE_f = pw_opE[forward_format]
lemmas evn_od_f = evn_od.inducts[forward_format]
lemmas fD_again = fD[forward_format]
lemmas fC_again = fC[forward_format]

declare nD [forward_format, seen]

context fixes T :: "'b mon" assumes T: "mon T"
begin
lemma nU: "x \<in> car \<Longrightarrow> y \<in> mon.car T \<Longrightarrow> op x x \<in> car"
  by (rule nD[OF mon_axiom])
lemma fU [forward_format]: "x \<in> car \<Longrightarrow> y \<in> mon.car T \<Longrightarrow> op x x \<in> car"
  by (rule nD[OF mon_axiom])
end

end

ML \<open>
  val moved = check_moved \<^context>;
  val _ = moved "a dest rule" @{thm mon.nD} @{thm mon.fD}
    {order = [2, 1], consumes = NONE, positions = [2]};
  val _ = moved "a simp rule" @{thm mon.nS} @{thm mon.fS}
    {order = [2, 1], consumes = NONE, positions = [2]};
  val _ = moved "a sym rule" @{thm mon.nsym} @{thm mon.fsym}
    {order = [2, 1], consumes = NONE, positions = [2]};
  val _ = moved "a trans rule" @{thm mon.ntrans} @{thm mon.ftrans}
    {order = [2, 3, 1], consumes = NONE, positions = [3]};
  val _ = moved "an elimination rule without case tags" @{thm mon.nE} @{thm mon.fE}
    {order = [2, 1, 3], consumes = NONE, positions = [2]};
  val _ = moved "a rule of inductive_cases" @{thm mon.pw_opE} @{thm mon.pw_opE_f}
    {order = [2, 1, 3, 4], consumes = NONE, positions = [2]};
  val _ = moved "consumes 1, case_names" @{thm mon.nC} @{thm mon.fC}
    {order = [2, 1, 3, 4], consumes = SOME "2", positions = [2]};
  val _ = moved "obtains with assumes" @{thm mon.nO} @{thm mon.fO}
    {order = [2, 1, 3, 4], consumes = SOME "2", positions = [2]};
  val _ = moved "cases of inductive" @{thm mon.pw.cases} @{thm mon.pw_cases_f}
    {order = [2, 1, 3, 4], consumes = SOME "2", positions = [2]};
  val _ = moved "induct of inductive" @{thm mon.pw.induct} @{thm mon.pw_induct_f}
    {order = [2, 1, 3, 4], consumes = SOME "2", positions = [2]};
  val _ = moved "coinduct" @{thm mon.inf.coinduct} @{thm mon.inf_coinduct_f}
    {order = [2, 1, 3], consumes = SOME "2", positions = [2]};
  val _ = moved "elims of fun" @{thm mon.pf.elims} @{thm mon.pf_elims_f}
    {order = [2, 1, 3, 4], consumes = SOME "2", positions = [2]};
  val _ = moved "consumes 2" @{thm mon.nC2} @{thm mon.fC2}
    {order = [2, 3, 1, 4], consumes = SOME "3", positions = [3]};
  val _ = moved "case_names alone" @{thm mon.nsplit} @{thm mon.fsplit}
    {order = [1, 2, 3], consumes = SOME "1", positions = [1]};
  val _ = moved "obtains without assumes" @{thm mon.nO0} @{thm mon.fO0}
    {order = [1, 2], consumes = SOME "1", positions = [1]};
  val _ = moved "cases of fun" @{thm mon.pf.cases} @{thm mon.pf_cases_f}
    {order = [1, 2, 3], consumes = SOME "1", positions = [1]};
  val _ = moved "induct of fun" @{thm mon.pf.induct} @{thm mon.pf_induct_f}
    {order = [1, 2, 3], consumes = SOME "1", positions = [1]};
  val _ = moved "a concept premise in the statement" @{thm mon.nH} @{thm mon.fH}
    {order = [3, 4, 1, 2], consumes = NONE, positions = [3, 4]};
  val _ = moved "obtains, assumes mon T" @{thm mon.nO1} @{thm mon.fO1}
    {order = [1, 2, 3], consumes = SOME "2", positions = [1, 2]};
  val _ = moved "no own premise" @{thm mon.nN} @{thm mon.fN}
    {order = [1], consumes = NONE, positions = [1]};
  val _ = moved "an unnamed context in the block" @{thm mon.nU} @{thm mon.fU}
    {order = [3, 4, 1, 2], consumes = NONE, positions = [3, 4]};

  (*the attribute on a moved rule: the same theorem with the same tags*)
  fun same_thm th th' =
    Thm.eq_thm_prop (th, th') andalso
      eq_set (op =) (apply2 (filter_out (fn (a, _) => a = Markup.nameN) o Thm.get_tags) (th, th'));
  val _ = check "forward_format again: the same theorem"
    (same_thm @{thm mon.fD} @{thm mon.fD_again} andalso same_thm @{thm mon.fC} @{thm mon.fC_again});

  (*declare: the declaration gets the moved rule, the theorem stays*)
  val _ = check "declare nD [forward_format, seen]: seen gets the moved rule, nD stays"
    (forall (fn th => Thm.eq_thm_prop (th, @{thm mon.fD}) andalso Rule_Cases.is_forward_format th)
        (Seen.get (Context.Theory \<^theory>)) andalso
      not (null (Seen.get (Context.Theory \<^theory>))) andalso
      Concept.concept_positions \<^context> @{thm mon.nD} = [1] andalso
      not (Rule_Cases.is_forward_format @{thm mon.nD}));

  (*the name is a tag too*)
  val _ = check "the names of moved rules"
    (map (Thm_Name.short o Thm.get_name_hint) [@{thm mon.fD}, @{thm mon.fC}, @{thm mon.pw_induct_f}] =
      map (prefix (Context.theory_name {long = false} \<^theory> ^ "."))
        ["mon.fD", "mon.fC", "mon.pw_induct_f"]);
\<close>


section \<open>Rules outside a block, headers, instance contexts\<close>

lemma thyD [forward_format]: "mon S \<Longrightarrow> x \<in> mon.car S \<Longrightarrow> mon.op S x x \<in> mon.car S"
  by (rule memD)

lemma thyE [forward_format]: "mon S \<Longrightarrow> x \<in> mon.car S \<Longrightarrow> (mon.op S x x \<in> mon.car S \<Longrightarrow> P) \<Longrightarrow> P"
  by (rule memE)

lemmas conjE_f = conjE[forward_format]
lemmas disjE_f = disjE[consumes 1, case_names left right, forward_format]

context fixes T :: "'b mon" assumes T: "mon T"
begin
lemma nV: "y \<in> mon.car T \<Longrightarrow> mon.op T y y \<in> mon.car T"
  by (rule memD[OF T])
lemma fV [forward_format]: "y \<in> mon.car T \<Longrightarrow> mon.op T y y \<in> mon.car T"
  by (rule memD[OF T])
end

context zm
begin
lemma nZ: "x \<in> car \<Longrightarrow> op x x \<in> car"
  by simp
lemma fZ [forward_format]: "x \<in> car \<Longrightarrow> op x x \<in> car"
  by simp
end

concept 'a hdr = hcar :: "'a set" + tg :: "'a \<Rightarrow> bool"
  + assumes hD [forward_format, seen]: "x \<in> hcar \<Longrightarrow> tg x"
    and hN: "x \<in> hcar \<Longrightarrow> tg x"

ML \<open>
  val moved = check_moved \<^context>;
  val _ = moved "a rule of a theory" @{thm memD} @{thm thyD}
    {order = [2, 1], consumes = NONE, positions = [2]};
  val _ = moved "an elimination rule of a theory" @{thm memE} @{thm thyE}
    {order = [2, 1, 3], consumes = NONE, positions = [2]};
  val _ = moved "conjE, no concept premise" @{thm conjE} @{thm conjE_f}
    {order = [1, 2], consumes = NONE, positions = []};
  val _ = moved "disjE with case tags, no concept premise" @{thm disjE} @{thm disjE_f}
    {order = [1, 2, 3], consumes = SOME "1", positions = []};
  val _ = moved "an unnamed context in a theory" @{thm nV} @{thm fV}
    {order = [2, 1], consumes = NONE, positions = [2]};
  val _ = moved "an instance context" @{thm zm.nZ} @{thm zm.fZ}
    {order = [1], consumes = NONE, positions = []};
  val _ = moved "an assumption of a header" @{thm hdr.hN} @{thm hdr.hD}
    {order = [2, 1], consumes = NONE, positions = [2]};
  val _ = check "an assumption of a header: the declaration gets the moved rule"
    (Thm.eq_thm_prop (hd (Seen.get (Context.Theory \<^theory>)), @{thm hdr.hD}));
  val _ = check "an assumption of a header: the rules of the concept have their concept premise first"
    (Concept_Package.the_concept \<^theory> (#1 (dest_Const \<^term>\<open>hdr\<close>))
      |> #components |> map #rule
      |> forall (fn th => Concept.concept_positions \<^context> th = [1]));
\<close>


section \<open>consumes and case_names in front of forward_format and behind it\<close>

context mon
begin

lemma fCb [forward_format, consumes 1, case_names sq other]:
  "x \<in> car \<Longrightarrow> (op x x \<in> car \<Longrightarrow> P) \<Longrightarrow> (x = e \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: nD[OF mon_axiom])
lemma fCbn [forward_format, consumes -2, case_names sq other]:
  "x \<in> car \<Longrightarrow> (op x x \<in> car \<Longrightarrow> P) \<Longrightarrow> (x = e \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: nD[OF mon_axiom])
lemma fCn [consumes -2, case_names sq other, forward_format]:
  "x \<in> car \<Longrightarrow> (op x x \<in> car \<Longrightarrow> P) \<Longrightarrow> (x = e \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: nD[OF mon_axiom])
lemma fCm [consumes 1, forward_format, case_names sq other]:
  "x \<in> car \<Longrightarrow> (op x x \<in> car \<Longrightarrow> P) \<Longrightarrow> (x = e \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: nD[OF mon_axiom])
lemma fC2b [forward_format, consumes 2, case_names both]:
  "x \<in> car \<Longrightarrow> y \<in> car \<Longrightarrow> (op x y \<in> car \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: closed[OF mon_axiom])
lemma fC2n [consumes -1, case_names both, forward_format]:
  "x \<in> car \<Longrightarrow> y \<in> car \<Longrightarrow> (op x y \<in> car \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: closed[OF mon_axiom])

text \<open>an induction rule: it is no elimination rule, so forward_format in front of its consumes
  takes all its own premises for consumed\<close>

lemma nI [consumes 1, case_names base step]:
  "pw x \<Longrightarrow> Q e \<Longrightarrow> (\<And>x. pw x \<Longrightarrow> Q x \<Longrightarrow> Q (op x x)) \<Longrightarrow> Q x"
  by (rule pw.induct[OF mon_axiom])
lemma fI [consumes 1, case_names base step, forward_format]:
  "pw x \<Longrightarrow> Q e \<Longrightarrow> (\<And>x. pw x \<Longrightarrow> Q x \<Longrightarrow> Q (op x x)) \<Longrightarrow> Q x"
  by (rule pw.induct[OF mon_axiom])
lemma fIn [consumes -2, case_names base step, forward_format]:
  "pw x \<Longrightarrow> Q e \<Longrightarrow> (\<And>x. pw x \<Longrightarrow> Q x \<Longrightarrow> Q (op x x)) \<Longrightarrow> Q x"
  by (rule pw.induct[OF mon_axiom])
lemma fIb [forward_format, consumes 1, case_names base step]:
  "pw x \<Longrightarrow> Q e \<Longrightarrow> (\<And>x. pw x \<Longrightarrow> Q x \<Longrightarrow> Q (op x x)) \<Longrightarrow> Q x"
  by (rule pw.induct[OF mon_axiom])
lemma fIbn [forward_format, consumes -2, case_names base step]:
  "pw x \<Longrightarrow> Q e \<Longrightarrow> (\<And>x. pw x \<Longrightarrow> Q x \<Longrightarrow> Q (op x x)) \<Longrightarrow> Q x"
  by (rule pw.induct[OF mon_axiom])

end

ML \<open>
  val ctxt = \<^context>;
  val moved = check_moved ctxt;
  val moved_C = {order = [2, 1, 3, 4], consumes = SOME "2", positions = [2]};
  val _ = moved "forward_format, consumes 1" @{thm mon.nC} @{thm mon.fCb} moved_C;
  val _ = moved "forward_format, consumes -2" @{thm mon.nC} @{thm mon.fCbn} moved_C;
  val _ = moved "consumes -2, forward_format" @{thm mon.nC} @{thm mon.fCn} moved_C;
  val _ = moved "consumes 1, forward_format, case_names" @{thm mon.nC} @{thm mon.fCm} moved_C;
  val moved_C2 = {order = [2, 3, 1, 4], consumes = SOME "3", positions = [3]};
  val _ = moved "forward_format, consumes 2" @{thm mon.nC2} @{thm mon.fC2b} moved_C2;
  val _ = moved "consumes -1, two own premises, forward_format" @{thm mon.nC2} @{thm mon.fC2n} moved_C2;
  val _ = moved "induction: consumes 1, forward_format" @{thm mon.nI} @{thm mon.fI} moved_C;
  val _ = moved "induction: consumes -2, forward_format" @{thm mon.nI} @{thm mon.fIn} moved_C;
  val _ = moved "induction: forward_format, consumes 1" @{thm mon.nI} @{thm mon.fIb}
    {order = [2, 3, 4, 1], consumes = SOME "1", positions = [4]};
  val _ = moved "induction: forward_format, consumes -2" @{thm mon.nI} @{thm mon.fIbn}
    {order = [2, 3, 4, 1], consumes = SOME "1", positions = [4]};

  (*the own premises are counted: from the front by a number from 0, from the end by a negative one*)
  val _ = check_consumes ctxt "nC, the concept premise first" @{thm mon.nC}
    [(0, 1), (1, 2), (2, 3), (3, 4), (~1, 3), (~2, 2)];
  val _ = check_consumes ctxt "fC, it behind the first own premise" @{thm mon.fC}
    [(0, 0), (1, 2), (2, 3), (3, 4), (~1, 3), (~2, 2)];
  val _ = check_consumes ctxt "fC2, it behind the second own premise" @{thm mon.fC2}
    [(0, 0), (1, 1), (2, 3), (3, 4), (~1, 3), (~2, 1)];
  val _ = check_consumes ctxt "fD, it last" @{thm mon.fD} [(0, 0), (1, 2), (~1, 0)];
  val _ = check_consumes ctxt "fH, two concept premises last" @{thm mon.fH} [(0, 0), (1, 1), (2, 4)];

  val _ = check_get ctxt "nC" @{thm mon.nC}
    {positions = [1], consumes = 2, own_consumes = 1, cases = ["sq", "other"]};
  val _ = check_get ctxt "fC" @{thm mon.fC}
    {positions = [2], consumes = 2, own_consumes = 1, cases = ["sq", "other"]};
  val _ = check_get ctxt "fC2" @{thm mon.fC2}
    {positions = [3], consumes = 3, own_consumes = 2, cases = ["both"]};
  val _ = check_get ctxt "fsplit" @{thm mon.fsplit}
    {positions = [1], consumes = 1, own_consumes = 0, cases = ["is_e", "not_e"]};
  val _ = check_get ctxt "fO1" @{thm mon.fO1}
    {positions = [1, 2], consumes = 2, own_consumes = 0, cases = ["1"]};
  val _ = check_get ctxt "pw_induct_f" @{thm mon.pw_induct_f}
    {positions = [2], consumes = 2, own_consumes = 1, cases = ["base", "step"]};
  val _ = check_get ctxt "fIb" @{thm mon.fIb}
    {positions = [4], consumes = 1, own_consumes = 1, cases = ["base", "step"]};
  val _ = check_get ctxt "fC[case_product fsplit]" @{thm mon.fC[case_product mon.fsplit]}
    {positions = [2, 3], consumes = 3, own_consumes = 1,
      cases = ["sq_is_e", "sq_not_e", "other_is_e", "other_not_e"]};
  val _ = check_get ctxt "nE, without case tags" @{thm mon.nE}
    {positions = [1], consumes = 1, own_consumes = 0, cases = ["1", "2"]};
  val _ = check_get ctxt "fE, without case tags" @{thm mon.fE}
    {positions = [2], consumes = 0, own_consumes = 0, cases = ["1", "2"]};
\<close>


section \<open>The methods on moved rules, in the block\<close>

text \<open>Facts are taken by position, so the fact for the own premise goes first.  Without facts
  a moved rule leaves the subgoals of the unmoved one, for erule, drule, frule, cases, induct
  and coinduct in the same order; rule leaves them in the order of the premises.\<close>

definition (in mon) rw :: "'a \<Rightarrow> bool"
  where "rw x \<longleftrightarrow> x \<in> car"

context mon
begin

lemma rwC [consumes 1, case_names A B, forward_format, cases pred: mon.rw]:
  "rw x \<Longrightarrow> (x = e \<Longrightarrow> P) \<Longrightarrow> (x \<noteq> e \<Longrightarrow> P) \<Longrightarrow> P"
  by blast

ML \<open>
  val ctxt = \<^context>;
  val x_in = assumed ctxt "x \<in> car";
  val pw_x = assumed ctxt "pw x";
  val rw_x = assumed ctxt "rw x";
  val none = Drule.asm_rl;
  val goal = "Q (x::'a) :: bool";
  val same = check_same ctxt o prefix "in the block: ";

  val _ = same "erule fE as nE" "erule" ("nE", []) ("fE", []) "x \<in> car \<Longrightarrow> Q";
  val _ = same "drule fD as nD" "drule" ("nD", []) ("fD", []) "x \<in> car \<Longrightarrow> Q";
  val _ = same "frule fD as nD" "frule" ("nD", []) ("fD", []) "x \<in> car \<Longrightarrow> Q";

  val _ = same "cases fC, x in car and _" "cases rule:"
    ("nC", [none, x_in]) ("fC", [x_in, none]) goal;
  val _ = same "cases fC, x in car alone" "cases rule:"
    ("nC", [none, x_in]) ("fC", [x_in]) goal;
  val _ = same "cases fC, both facts" "cases rule:"
    ("nC", [@{thm mon_axiom}, x_in]) ("fC", [x_in, @{thm mon_axiom}]) goal;
  val _ = same "cases fC, x in car and a further fact" "cases rule:"
    ("nC", [none, x_in, pw_x]) ("fC", [x_in, pw_x]) goal;
  val _ = same "cases x rule: fC, no fact" "cases x rule:" ("nC", []) ("fC", []) goal;
  val _ = same "cases pw_cases_f, pw x alone" "cases rule:"
    ("pw.cases", [none, pw_x]) ("pw_cases_f", [pw_x]) goal;
  val _ = same "cases fsplit" "cases rule:" ("nsplit", []) ("fsplit", []) goal;
  val _ = same "induct pw_induct_f, pw x alone" "induct rule:"
    ("pw.induct", [none, pw_x]) ("pw_induct_f", [pw_x]) goal;
  val _ = same "induct pw_induct_f, both facts" "induct rule:"
    ("pw.induct", [@{thm mon_axiom}, pw_x]) ("pw_induct_f", [pw_x, @{thm mon_axiom}]) goal;
  val _ = same "induction pw_induct_f, pw x alone" "induction rule:"
    ("pw.induct", [none, pw_x]) ("pw_induct_f", [pw_x]) goal;
  val _ = same "induct pf_induct_f" "induct n rule:"
    ("pf.induct", []) ("pf_induct_f", []) "pf n \<in> car";
  val _ = same "coinduct inf_coinduct_f" "coinduct x rule:"
    ("inf.coinduct", []) ("inf_coinduct_f", []) "inf x";
  val _ = same "coinduction inf_coinduct_f" "coinduction rule:"
    ("inf.coinduct", []) ("inf_coinduct_f", []) "inf x";
  val _ = same "case_tac pw_cases_f" "case_tac x rule:"
    ("pw.cases", []) ("pw_cases_f", []) "pw x \<Longrightarrow> Q";

  val st = run ctxt [x_in] "cases rule: fC" [goal];
  val _ = check "in the block: cases fC with x in car alone: mon first, the cases sq, other"
    (first_is_concept ctxt st andalso case_names st = ["sq", "other"] andalso length (subgoals st) = 3);

  (*picked by the fact, without rule*)
  val st = run ctxt [rw_x] "cases" [goal];
  val _ = check "in the block: cases with rw x alone picks the moved rule rwC"
    (first_is_concept ctxt st andalso case_names st = ["A", "B"]);

  val prem_of = map Logic.strip_assums_concl o subgoals;
  val _ = check "in the block: rule fD without facts: the subgoals in the order of the premises"
    (case prem_of (run ctxt [] "rule fD" ["op x x \<in> car"]) of
      [p, q] => p aconv Thm.prop_of x_in andalso is_concept_goal ctxt \<^const_name>\<open>mon\<close> q
    | _ => false);
  val _ = check "in the block: rule fD with x in car: the subgoal mon alone"
    (case prem_of (run ctxt [x_in] "rule fD" ["op x x \<in> car"]) of
      [q] => is_concept_goal ctxt \<^const_name>\<open>mon\<close> q
    | _ => false);
  val _ = check "in the block: rule nD does not take x in car alone"
    (fails ctxt [x_in] "rule nD" ["op x x \<in> car"]);
\<close>

lemma assumes a: "x \<in> car" shows "op x x \<in> car"
  using a
proof (rule fD)
  show "mon \<S>" by (rule mon_axiom)
qed

lemma assumes a: "x \<in> car" shows "x = e \<or> op x x \<in> car"
  using a
proof (cases rule: fC)
  show "mon \<S>" by (rule mon_axiom)
next
  case sq then show ?thesis ..
next
  case other then show ?thesis ..
qed

lemma assumes "pw x" shows "x \<in> car"
  using assms
proof (induct rule: pw_induct_f)
  show "mon \<S>" by (rule mon_axiom)
next
  case base show ?case by (rule e_in[OF mon_axiom])
next
  case (step x) then show ?case by (intro nD[OF mon_axiom])
qed

lemma assumes a: "x = op e y" and b: "y = z" shows "x = op e z"
proof -
  have "x = op e y" by (rule a)
  also have "y = z" by (rule b)
  finally (ftrans) have r: "mon \<S> \<Longrightarrow> x = op e z" .
  show ?thesis by (rule r[OF mon_axiom])
qed

end


section \<open>The methods on moved rules, in a theory\<close>

ML \<open>
  val ctxt = fixed [("x", \<^typ>\<open>nat\<close>)] \<^context>;
  val x_in = assumed ctxt "x \<in> mon.car zm";
  val pw_x = assumed ctxt "mon.pw zm x";
  val none = Drule.asm_rl;
  val same = check_same ctxt o prefix "in a theory: ";

  val _ = same "erule" "erule" ("memE", []) ("thyE", []) "x \<in> mon.car zm \<Longrightarrow> Q";
  val _ = same "drule" "drule" ("memD", []) ("thyD", []) "x \<in> mon.car zm \<Longrightarrow> Q";
  val _ = same "frule" "frule" ("memD", []) ("thyD", []) "x \<in> mon.car zm \<Longrightarrow> Q";
  val _ = same "erule, a rule of the block" "erule"
    ("mon.nE", []) ("mon.fE", []) "x \<in> mon.car zm \<Longrightarrow> Q";
  val _ = same "cases, one fact" "cases rule:"
    ("mon.nC", [none, x_in]) ("mon.fC", [x_in]) "even x";
  val _ = same "cases, both facts" "cases rule:"
    ("mon.nC", [@{thm zm}, x_in]) ("mon.fC", [x_in, @{thm zm}]) "even x";
  val _ = same "induct, one fact" "induct rule:"
    ("mon.pw.induct", [none, pw_x]) ("mon.pw_induct_f", [pw_x]) "even x";
  val _ = same "induct, both facts" "induct rule:"
    ("mon.pw.induct", [@{thm zm}, pw_x]) ("mon.pw_induct_f", [pw_x, @{thm zm}]) "even x";

  val st = run ctxt [x_in] "rule mon.fD" ["mon.op zm x x \<in> mon.car zm"];
  val _ = check "in a theory: rule with x in car: the subgoal mon alone"
    (first_is_concept ctxt st andalso length (subgoals st) = 1);
  val _ = check "in a theory: rule with both facts: no subgoal"
    (null (subgoals (run ctxt [x_in, @{thm zm}] "rule mon.fD" ["mon.op zm x x \<in> mon.car zm"])));

  (*what the classical tools keep of a moved rule and of an unmoved one*)
  val _ = check "in a theory: the elimination rule that dest and elim make is the same"
    (Thm.eq_thm_prop (apply2 (Concept.kind_make_elim ctxt Bires.elim_kind) (@{thm memE}, @{thm thyE})));
\<close>

lemma "mon T \<Longrightarrow> a \<in> mon.car T \<Longrightarrow> mon.op T a a \<in> mon.car T"
  by (blast dest: thyD)

lemma "mon T \<Longrightarrow> a \<in> mon.car T \<Longrightarrow> mon.op T a a \<in> mon.car T"
  by (blast elim: thyE)

lemma "mon T \<Longrightarrow> a \<in> mon.car T \<Longrightarrow> mon.op T a a \<in> mon.car T"
  by (simp only: mon.fS)

lemma assumes T: "mon T" and a: "a \<in> mon.car T" shows "mon.op T a a \<in> mon.car T"
  by (rule thyD[OF a T])

lemma assumes T: "mon T" and a: "a \<in> mon.car T" shows "mon.op T a a = mon.e T \<or> a \<in> mon.car T"
  using a
proof (cases rule: mon.fC)
  show "mon T" by (rule T)
next
  case sq show ?thesis using a ..
next
  case other show ?thesis using a ..
qed

lemma assumes T: "mon T" and "mon.pw T a" shows "a \<in> mon.car T"
  using assms(2)
proof (induct rule: mon.pw_induct_f)
  show "mon T" by (rule T)
next
  case base show ?case by (rule mon.e_in[OF T])
next
  case (step x) then show ?case by (intro memD[OF T])
qed


section \<open>mutual_rule\<close>

ML \<open>
  val ctxt = \<^context>;
  val unmoved = @{thms mon.evn_od.inducts};
  val moved = @{thms mon.evn_od_f};
  val _ = List.app (fn (th0, th) => check_moved ctxt "a rule of mutual induction" th0 th
    {order = [2, 1, 3, 4, 5], consumes = SOME "2", positions = [2]}) (unmoved ~~ moved);
  val joined = the (Rule_Cases.mutual_rule ctxt unmoved);
  fun check_joined name ths =
    (case Rule_Cases.mutual_rule ctxt ths of
      SOME (ns, th) =>
        check ("mutual_rule of " ^ name ^ ": own premises consumed " ^
            space_implode " " (map string_of_int ns) ^ ", concept premises at " ^
            space_implode " " (map string_of_int (Concept.concept_positions ctxt th)) ^
            ", consumes " ^ string_of_int (Rule_Cases.get_consumes th))
          (ns = [1, 1] andalso Thm.eq_thm_prop (th, #2 joined) andalso
            Concept.concept_positions ctxt th = [1] andalso Rule_Cases.get_consumes th = 1)
    | NONE => check ("mutual_rule of " ^ name) false);
  val _ = check_joined "two unmoved rules" unmoved;
  val _ = check_joined "two moved rules" moved;
  val _ = check_joined "an unmoved and a moved rule" [hd unmoved, nth moved 1];
  val _ = check "mutual_rule: the joined rule is in forward format as it is"
    (Thm.eq_thm_prop (Rule_Cases.in_forward_format ctxt (#2 joined), #2 joined));

  val goals = ["mon.evn zm x \<Longrightarrow> even x", "mon.od zm y \<Longrightarrow> even y"];
  val st_n = run ctxt [] "induct x and y rule: mon.evn_od.inducts" goals;
  val st_f = run ctxt [] "induct x and y rule: mon.evn_od_f" goals;
  val _ = check "mutual induct with moved rules: the subgoals and cases of the unmoved ones"
    (same_order (subgoals st_n) (subgoals st_f) andalso case_names st_n = case_names st_f);
\<close>


section \<open>Rules without the tag; save\<close>

ML \<open>
  val ctxt = \<^context>;
  val _ = check "rules without the attribute have no tag"
    (not (exists Rule_Cases.is_forward_format
      [@{thm mon.nD}, @{thm mon.nC}, @{thm mon.pw.induct}, @{thm mon.pf.elims}, @{thm memD}, @{thm conjE}]));
  val bare = Thm.map_tags (K []);
  val _ = check "save: a rule without the tag gives none"
    (not (Rule_Cases.is_forward_format (Rule_Cases.save @{thm mon.nC} (bare @{thm mon.nC}))));
  val _ = check "save: a rule with the tag gives it"
    (Rule_Cases.is_forward_format (Rule_Cases.save @{thm mon.fC} (bare @{thm mon.fC})));
  val _ = check "save: the case tags with it"
    (consumes_tag (Rule_Cases.save @{thm mon.fC} (bare @{thm mon.fC})) = SOME "2");

  (*a tagged rule under the hypothesis mon S leaves it: the premise goes in front, the tags are
    put back, consumes counts the premise, and in_forward_format gives the rule its form*)
  val r = @{thm mon.fC};
  val ((_, [th]), ctxt') = Variable.import true [r] ctxt;
  val A = Thm.cprem_of th 2;
  val inside =
    Thm.implies_elim (Drule.rearrange_prems [1] th) (Thm.assume A)
    |> Rule_Cases.save r |> Rule_Cases.put_consumes (SOME 1);
  val outside =
    Thm.implies_intr A inside |> Rule_Cases.save inside |> Rule_Cases.add_consumes 1;
  val placed = Rule_Cases.in_forward_format ctxt' outside;
  val _ = check "a premise added in front of a tagged rule: in_forward_format puts it in place"
    (Concept.concept_positions ctxt' outside = [1] andalso Thm.eq_thm_prop (placed, th) andalso
      consumes_tag placed = SOME "2" andalso
      Rule_Cases.concept_get ctxt' placed = Rule_Cases.concept_get ctxt r);
\<close>


section \<open>What keeps the tag and what loses it\<close>

text \<open>The checks "keeps" are of \<open>Rule_Cases.save\<close> as the tools of Pure and concept call it.\<close>

ML \<open>
  (*the concept premises at these positions, and the tag*)
  fun keeps ctxt name th positions =
    (check (name ^ ": the place of the concept premises")
        (Concept.concept_positions ctxt th = positions);
     check ("keeps the tag: " ^ name) (Rule_Cases.is_forward_format th));
  val _ = keeps \<^context> "mutual_rule"
    (#2 (the (Rule_Cases.mutual_rule \<^context> @{thms mon.evn_od_f}))) [1];
\<close>
ML \<open>val _ = keeps \<^context> "of" @{thm mon.fC[of a]} [2]\<close>
ML \<open>val _ = keeps \<^context> "where" @{thm mon.fC[where x = a]} [2]\<close>
ML \<open>
  val th = @{thm mon.pw_induct_f[params and and u]};
  val _ = check "params names the parameter of the third own premise"
    (map #1 (Logic.strip_params (Thm.prem_of th 4)) = ["u"]);
  val _ = keeps \<^context> "params" th [2];
\<close>
ML \<open>val _ = keeps \<^context> "xOF at an own premise" @{thm mon.fC2[xOF mon.fN[OF zm]]} [2]\<close>
ML \<open>val _ = keeps \<^context> "xOF at the concept premise" @{thm mon.fC[xOF _ zm]} []\<close>
ML \<open>
  fun loses name th = check ("loses the tag: " ^ name) (not (Rule_Cases.is_forward_format th));
  val _ = loses "OF" @{thm mon.fC[OF _ zm]};
  val _ = loses "THEN" @{thm mon.fC[THEN disjI1]};
  val _ = loses "rotated" @{thm mon.fC[rotated]};
  val _ = loses "symmetric" @{thm mon.fS[symmetric]};
\<close>


section \<open>The import: copies of rules with the tag, and their notes\<close>

text \<open>In a copy of a rule with the tag, the premises that the place brings stand where the filled
  concept premise stands, behind the major premises, as OF puts the premises of a fact: q at an
  instance with a condition and at a view, the premises of a fact given to xOF or of_concept.
  consumes counts them, the case names stay, and the note that a host gets has them in front.  A
  theorem with the tag that a block stores is noted with a concept premise in front.\<close>

concept 'a hm = M: "'a mon" + f :: "'a \<Rightarrow> 'a"

axiomatization Ev Od :: "nat set" and Cnd :: bool
  where Ev_zero: "0 \<in> Ev" and Ev_add: "x \<in> Ev \<Longrightarrow> y \<in> Ev \<Longrightarrow> x + y \<in> Ev"
    and Od_zero: "Cnd \<Longrightarrow> 0 \<in> Od" and Od_add: "Cnd \<Longrightarrow> x \<in> Od \<Longrightarrow> y \<in> Od \<Longrightarrow> x + y \<in> Od"

concept_instance ze: "nat mon" where car = "Ev" (transparent) op = "(+)" (transparent)
  e = "0" (transparent)
  by (auto intro: Ev_zero Ev_add)

concept_instance zc: "nat mon" where car = "Od" (transparent) op = "(+)" (transparent)
  e = "0" (transparent)
  if c: "Cnd"
  using c by (auto intro: Od_zero Od_add)

axiomatization G :: "nat \<Rightarrow> nat mon" where hG: "0 < n \<Longrightarrow> mon (G n)"

declare hG [concept_intro]

text \<open>Rules of the block with the tag, which every site binds by name; with two concept premises,
  with the tag and without; one in a context inside the block\<close>

context mon
begin

lemma iC [consumes 1, case_names sq other, forward_format, concept_export]:
  "x \<in> car \<Longrightarrow> (op x x \<in> car \<Longrightarrow> P) \<Longrightarrow> (x = e \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: closed[OF mon_axiom])
lemma iD [forward_format, dest, concept_export]: "x \<in> car \<Longrightarrow> op x x \<in> car"
  by (blast intro: closed[OF mon_axiom])

lemma fH2 [consumes 1, case_names sq, forward_format, concept_export]:
  "hm T \<Longrightarrow> x \<in> car \<Longrightarrow> (op x x \<in> car \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: closed[OF mon_axiom])
lemma nH2 [consumes 1, case_names sq, concept_export]:
  "hm T \<Longrightarrow> x \<in> car \<Longrightarrow> (op x e \<in> car \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: closed[OF mon_axiom] e_in[OF mon_axiom])

lemma fI2 [forward_format, intro]:
  "hm T \<Longrightarrow> x \<in> car \<Longrightarrow> x \<in> mon.car (hm.M T) \<Longrightarrow> op x x \<in> car"
  by (blast intro: closed[OF mon_axiom])
lemma nI2 [intro]:
  "hm T \<Longrightarrow> x \<in> car \<Longrightarrow> x \<in> mon.car (hm.M T) \<Longrightarrow> op x e \<in> car"
  by (blast intro: closed[OF mon_axiom] e_in[OF mon_axiom])

lemma fJ [forward_format, intro]:
  "hm T \<Longrightarrow> x \<in> car \<Longrightarrow> x \<in> mon.car (hm.M T) \<Longrightarrow> op (op x x) x \<in> car"
  by (blast intro: closed[OF mon_axiom])
lemma nJ [intro]:
  "hm T \<Longrightarrow> x \<in> car \<Longrightarrow> x \<in> mon.car (hm.M T) \<Longrightarrow> op e x \<in> car"
  by (blast intro: closed[OF mon_axiom] e_in[OF mon_axiom])

context fixes n :: nat assumes pos: "0 < n"
begin
lemma rN [forward_format, dest]: "x \<in> car \<Longrightarrow> op x (op x x) \<in> car"
  by (blast intro: closed[OF mon_axiom])
end

end

text \<open>Facts that a block stores as they are: with the tag and without, written with the major
  premise first; declared in the block of another concept; with a first concept premise of the
  base concept; with one concept premise, which the part that simp matches does not have\<close>

lemma tW [consumes 1, case_names sq, forward_format]:
  "x \<in> mon.car S \<Longrightarrow> mon S \<Longrightarrow> hm T \<Longrightarrow> (mon.op S x x \<in> mon.car S \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast dest: memD)
lemma tV [consumes 1, case_names sq]:
  "x \<in> mon.car S \<Longrightarrow> mon S \<Longrightarrow> hm T \<Longrightarrow> (mon.op S x x \<in> mon.car S \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast dest: memD)

lemma tHm [consumes 1, case_names sq, forward_format]:
  "x \<in> mon.car S \<Longrightarrow> mon S \<Longrightarrow> hm T \<Longrightarrow> (mon.op S (mon.e S) x \<in> mon.car S \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: mon.closed mon.e_in)
lemma nHm [consumes 1, case_names sq]:
  "mon S \<Longrightarrow> hm T \<Longrightarrow> x \<in> mon.car S \<Longrightarrow> (mon.op S x (mon.e S) \<in> mon.car S \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: mon.closed mon.e_in)

lemma tB [forward_format]:
  "x \<in> mon.car S \<Longrightarrow> concept (K :: 'b mon) \<Longrightarrow> mon S \<Longrightarrow> mon.op S x (mon.op S x x) \<in> mon.car S"
  by (blast intro: mon.closed)

axiomatization Pt :: "'a \<Rightarrow> bool" where Pt_mon: "mon S \<Longrightarrow> x \<in> mon.car S \<Longrightarrow> Pt x"

lemma tS [forward_format]: "x \<in> mon.car S \<Longrightarrow> mon S \<Longrightarrow> Pt x = True"
  by (simp add: Pt_mon[of S])

declare (in mon) tW [concept_export]
declare (in mon) tV [concept_export]
declare (in hm) tHm [concept_export]
declare (in hm) nHm [concept_export]
declare (in mon) tB [concept_export]
declare (in mon) tS [simp]

text \<open>An assumption of a header with the tag\<close>

concept 'a hq = qc :: "'a set" + qo :: "'a \<Rightarrow> 'a"
  + assumes qa [forward_format, dest]: "x \<in> qc \<Longrightarrow> qo x \<in> qc"
    and qb [dest]: "x \<in> qc \<Longrightarrow> qo (qo x) \<in> qc"

axiomatization Eq :: "nat set" where Eq_Suc: "x \<in> Eq \<Longrightarrow> Suc x \<in> Eq"

concept_instance zq: "nat hq" where qc = "Eq" (transparent) qo = "Suc" (transparent)
  by (auto intro: Eq_Suc)

ML \<open>
  type note = Concept_Import.note;

  (*the notes of the concept c with the name b, as a site binds it*)
  fun notes_named thy c b =
    Concept_Import.notes_of thy (Sign.intern_const thy c)
    |> filter (fn {binding, ...}: note =>
      (case binding of SOME b' => Binding.long_name_of b' = b | NONE => false));

  (*its one note that is no deletion: its concept premise first and the tag*)
  fun noted_in_front ctxt c b positions =
    (case notes_named (Proof_Context.theory_of ctxt) c b |> filter_out (fn {sources, ...}: note =>
        exists Concept_Import.is_deletion sources) of
      [{rule, ...}: note] =>
        Concept.concept_positions ctxt rule = positions andalso Rule_Cases.is_forward_format rule
    | _ => false);

  fun fixed_point ctxt th = Thm.eq_thm_prop (th, Rule_Cases.in_forward_format ctxt th);

  fun in_claset ctxt th =
    not (null (Classical.dest_decls ctxt (fn (th', _) => Thm.eq_thm_prop (th, th'))));

  fun schematic_prop ctxt = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt);
\<close>

ML \<open>
  val ctxt = \<^context>;

  (*q behind the major premises*)
  val _ = check_get ctxt "zc.mon.iC, q concept zc" @{thm zc.mon.iC}
    {positions = [2], consumes = 2, own_consumes = 1, cases = ["sq", "other"]};
  val _ = check_get ctxt "hm.M.mon.iC, q hm ?S" @{thm hm.M.mon.iC}
    {positions = [2], consumes = 2, own_consumes = 1, cases = ["sq", "other"]};
  val _ = check "zc.mon.iD: q behind the major premise"
    (Concept.concept_positions ctxt @{thm zc.mon.iD} = [2] andalso Thm.nprems_of @{thm zc.mon.iD} = 2);
  val _ = check "zc.mon.iC, hm.M.mon.iC, zc.mon.iD: the tag, in forward format"
    (forall (fn th => Rule_Cases.is_forward_format th andalso fixed_point ctxt th)
      @{thms zc.mon.iC hm.M.mon.iC zc.mon.iD});
  val _ = check "the note of hm that the view gives: hm ?S first, the tag"
    (noted_in_front ctxt "hm" "M.mon.iC" [1]);

  (*every copy with the tag that a site holds, that of an untagged twin beside it too*)
  val held =
    Concept_Import.site_names \<^theory>
    |> maps (Concept_Import.copies_at \<^theory> #> maps (fn {held, ...}: Concept_Import.copy => held))
    |> filter Rule_Cases.is_forward_format;
  val bad = filter_out (fixed_point ctxt) held;
  val _ = List.app (fn th => out ("     not in forward format: " ^
    Protocol_Message.clean_output (Pretty.unformatted_string_of (Thm.pretty_thm ctxt th)))) bad;
  val _ = check ("the copies with the tag at the sites are in forward format: " ^
      string_of_int (length held) ^ " copies")
    (not (null held) andalso null bad);

  (*uses with the major fact alone, and OF by position*)
  val ctxt = fixed [("x", \<^typ>\<open>nat\<close>)] \<^context>;
  val x_od = assumed ctxt "x \<in> Od";
  val is_zc = is_concept_goal ctxt \<^const_name>\<open>concept\<close>;
  val st = run ctxt [x_od] "cases rule: zc.mon.iC" ["Q (x::nat) :: bool"];
  val _ = check "cases rule: zc.mon.iC with x in Od: concept zc first, the cases sq, other"
    ((case subgoals st of [p, _, _] => is_zc p | _ => false) andalso case_names st = ["sq", "other"]);
  val _ = check "rule zc.mon.iD with x in Od: the subgoal concept zc alone"
    (case subgoals (run ctxt [x_od] "rule zc.mon.iD" ["x + x \<in> Od"]) of
      [p] => is_zc p
    | _ => false);
  val _ = check "zc.mon.iD[OF x in Od]: concept zc left"
    (case Thm.prems_of (@{thm zc.mon.iD} OF [x_od]) of [p] => is_zc p | _ => false);
  val ctxt = fixed [("T", \<^typ>\<open>nat hm\<close>), ("x", \<^typ>\<open>nat\<close>)] \<^context>;
  val x_m = assumed ctxt "x \<in> mon.car (hm.M T)";
  val st = run ctxt [x_m] "cases rule: hm.M.mon.iC" ["Q (x::nat) :: bool"];
  val _ = check "cases rule: hm.M.mon.iC with x in car: hm T first, the cases sq, other"
    ((case subgoals st of
      [p, _, _] => is_concept_goal ctxt \<^const_name>\<open>hm\<close> p
    | _ => false) andalso case_names st = ["sq", "other"]);
\<close>

ML \<open>
  val ctxt = \<^context>;
  (*xOF at a fact with a premise that is no concept fact: as OF puts it*)
  val th = @{thm mon.fC[xOF _ hG]};
  val _ = check "mon.fC[xOF _ hG]: 0 < n behind the major premise, as mon.fC[OF _ hG]"
    (Thm.equiv_thm \<^theory> (th, @{thm mon.fC[OF _ hG]}) andalso Rule_Cases.is_forward_format th);
  val _ = check_get ctxt "mon.fC[xOF _ hG]" th
    {positions = [], consumes = 2, own_consumes = 2, cases = ["sq", "other"]};
  val ctxt = fixed [("x", \<^typ>\<open>nat\<close>), ("n", \<^typ>\<open>nat\<close>)] \<^context>;
  val x_g = assumed ctxt "x \<in> mon.car (G n)";
  val pos = \<^prop>\<open>0 < (n::nat)\<close>;
  val st = run ctxt [x_g] "cases rule: mon.fC[xOF _ hG]" ["Q (x::nat) :: bool"];
  val _ = check "cases rule: mon.fC[xOF _ hG] with x in car: 0 < n first, the cases sq, other"
    ((case subgoals st of [p, _, _] => p aconv pos | _ => false) andalso
      case_names st = ["sq", "other"]);
  val _ = check "drule mon.fD[xOF _ hG]: 0 < n left"
    (case subgoals (run ctxt [] "drule mon.fD[xOF _ hG]"
        ["x \<in> mon.car (G n) \<Longrightarrow> mon.op (G n) x x \<in> mon.car (G n)"]) of
      p :: _ => Logic.strip_assums_concl p aconv pos
    | [] => false);
\<close>

axiomatization K :: "nat \<Rightarrow> nat hm \<Rightarrow> nat mon" and X :: "nat hq \<Rightarrow> nat hm"
  where hK: "hm T \<Longrightarrow> 0 < n \<Longrightarrow> mon (K n T)" and hX: "hq U \<Longrightarrow> hm (X U)"

ML \<open>
  val ctxt = \<^context>;
  (*xOF at a fact with a concept premise before a plain one, at a rule with two major premises:
    the fact's premises behind both, its concept premise last*)
  val th = @{thm mon.fC2[xOF _ _ hK]};
  val _ = check "mon.fC2[xOF _ _ hK]: x, y, 0 < n, hm T"
    (eq_list (Pattern.matches \<^theory>)
      (map (schematic_prop ctxt) ["?x \<in> mon.car (K ?n ?T)", "?y \<in> mon.car (K ?n ?T)",
         "0 < (?n::nat)", "hm (?T::nat hm)"],
       take 4 (Thm.prems_of th)));
  val _ = check_get ctxt "mon.fC2[xOF _ _ hK]" th
    {positions = [4], consumes = 4, own_consumes = 3, cases = ["both"]};
  (*xOF at the second concept premise, at a fact whose premise is a concept fact: that premise
    behind the rule's first concept premise, as OF puts it*)
  val th = @{thm mon.fH2[xOF _ _ hX]};
  val _ = check "mon.fH2[xOF _ _ hX]: hq U behind mon ?S, as mon.fH2[OF _ _ hX]"
    (Thm.equiv_thm \<^theory> (th, @{thm mon.fH2[OF _ _ hX]}) andalso Rule_Cases.is_forward_format th);
\<close>

context fixes n :: nat
begin
ML \<open>
  (*of_concept at a fact with a premise: the same*)
  val ctxt = fixed [("x", \<^typ>\<open>nat\<close>)] \<^context>;
  val th = @{thm mon.fC[of_concept "mon (G n)"]};
  val _ = check "mon.fC[of_concept \"mon (G n)\"]: x in car (G n), then 0 < n"
    (case Thm.prems_of th of
      a :: b :: _ => a aconv schematic_prop ctxt "?x \<in> mon.car (G n)" andalso b aconv \<^prop>\<open>0 < n\<close>
    | _ => false);
  val st = run ctxt [assumed ctxt "x \<in> mon.car (G n)"]
    "cases rule: mon.fC[of_concept \"mon (G n)\"]" ["Q (x::nat) :: bool"];
  val _ = check "cases rule: mon.fC[of_concept \"mon (G n)\"] with x in car: 0 < n first"
    ((case subgoals st of [p, _, _] => p aconv \<^prop>\<open>0 < n\<close> | _ => false) andalso
      case_names st = ["sq", "other"]);
\<close>
end

ML \<open>
  val ctxt = \<^context>;
  (*a block result with two concept premises is a note, with copies*)
  val _ = check "fH2: a note of mon, mon ?S first, the tag" (noted_in_front ctxt "mon" "fH2" [1, 3]);
  val _ = check_get ctxt "zc.mon.fH2" @{thm zc.mon.fH2}
    {positions = [2, 3], consumes = 3, own_consumes = 1, cases = ["sq"]};
  val _ = check "fH2: copies at ze, zc and hm.M, in forward format"
    (forall (fixed_point ctxt) @{thms ze.mon.fH2 zc.mon.fH2 hm.M.mon.fH2});
  val _ = check "fI2: a note of mon, mon ?S first, the tag" (noted_in_front ctxt "mon" "fI2" [1, 4]);
  (*a result in a context inside the block, a header assumption*)
  val _ = check "rN: a note of mon, mon ?S first, the tag" (noted_in_front ctxt "mon" "rN" [1]);
  val _ = check "rN: its copy at ze" (Thm.nprems_of @{thm ze.mon.rN} = 2);
  val _ = check "qa: a note of hq, hq ?S first, the tag" (noted_in_front ctxt "hq" "qa" [1]);
  val _ = check "qa: its copy at zq, declared dest"
    (Thm.prop_of @{thm zq.hq.qa} aconv schematic_prop ctxt "?x \<in> Eq \<Longrightarrow> Suc ?x \<in> Eq" andalso
      in_claset ctxt @{thm zq.hq.qa});
  (*facts stored as they are*)
  val _ = check "tW, the tag, x first: a note of mon" (noted_in_front ctxt "mon" "tW" [1, 3]);
  val _ = check "tV, no tag, x first: no note" (null (notes_named \<^theory> "mon" "tV"));
  val _ = check "tHm, declared in hm: a note of mon" (noted_in_front ctxt "mon" "tHm" [1, 3]);
  val _ = check "nHm, declared in hm: a note of mon" (length (notes_named \<^theory> "mon" "nHm") = 1);
  val _ = check "tB, concept ?K first: no note"
    (null (notes_named \<^theory> "mon" "tB") andalso null (notes_named \<^theory> "hm" "tB"));
  val _ = check "tS, one concept premise: a note of mon, its copy at ze"
    (noted_in_front ctxt "mon" "tS" [1] andalso
      Thm.prop_of @{thm ze.mon.tS} aconv schematic_prop ctxt "?x \<in> Ev \<Longrightarrow> Pt ?x");
\<close>

text \<open>A copy at a view declared again in the block of the host; deletions in a theory and in the
  block\<close>

declare (in hm) hm.M.mon.fH2 [elim]
declare (in hm) hm.M.mon.nH2 [elim]

declare mon.fI2 [rule del]
declare mon.nI2 [rule del]
declare (in mon) fJ [rule del]
declare (in mon) nJ [rule del]

ML \<open>
  val ctxt = \<^context>;
  val thy = \<^theory>;
  (*the own notes of hm with elim, not made at a site: the two copies declared again*)
  val again =
    Concept_Import.notes_of thy \<^const_name>\<open>hm\<close>
    |> filter (fn {origin, sources, ...}: note =>
      is_none origin andalso exists (fn src => #1 (Token.name_of_src src) = "HOL.elim") sources);
  (*the same as a note of hm that the host's view made*)
  fun as_host b rule =
    exists (fn {rule = host, ...}: note => Thm.eq_thm_prop (rule, host)) (notes_named thy "hm" b);
  val _ =
    check "hm.M.mon.fH2 [elim] in the block of hm: an own note as the host's note M.mon.fH2, the tag"
      (exists (fn {rule, ...}: note =>
          Rule_Cases.is_forward_format rule andalso Concept.concept_positions ctxt rule = [1, 3] andalso
            as_host "M.mon.fH2" rule)
        again);
  val _ = check "hm.M.mon.nH2 [elim] in the block of hm: an own note as the host's note M.mon.nH2"
    (exists (fn {rule, ...}: note =>
        not (Rule_Cases.is_forward_format rule) andalso as_host "M.mon.nH2" rule)
      again);
  (*the note of the rule that is no deletion*)
  fun block_note b =
    (case notes_named thy "mon" b |> filter_out (fn {sources, ...}: note =>
        exists Concept_Import.is_deletion sources) of
      [{rule, ...}: note] => SOME rule
    | _ => NONE);
  (*one deletion note of the rule as its note has it*)
  fun deleted b =
    (case block_note b of
      SOME rule =>
        length (Concept_Import.notes_of thy \<^const_name>\<open>mon\<close>
          |> filter (fn {sources, rule = rule', ...}: note =>
            exists Concept_Import.is_deletion sources andalso Thm.eq_thm_prop (rule, rule'))) = 1
    | NONE => false);
  val _ = check "rule del at theory level: one deletion note each of fI2 and nI2"
    (deleted "fI2" andalso deleted "nI2");
  val _ = check "rule del in the block: one deletion note each of fJ and nJ"
    (deleted "fJ" andalso deleted "nJ");
  (*before fI2 and nI2 are added again*)
  val mon_notes = length (Concept_Import.notes_of thy \<^const_name>\<open>mon\<close>);
  val fI2_note = the (block_note "fI2");
  val nI2_note = the (block_note "nI2");
\<close>

text \<open>Rules that are notes added again in a theory after their deletion\<close>

declare mon.fI2 [intro]
declare mon.nI2 [intro]

ML \<open>
  (*the notes of mon that the two declarations add: as the notes of the block, source intro*)
  val added = drop mon_notes (Concept_Import.notes_of \<^theory> \<^const_name>\<open>mon\<close>);
  fun added_as rule tagged =
    exists (fn {rule = rule', sources, origin, ...}: note =>
        Thm.eq_thm_prop (rule, rule') andalso Rule_Cases.is_forward_format rule' = tagged andalso
          is_none origin andalso
          exists (fn src => #1 (Token.name_of_src src) = "HOL.intro") sources)
      added;
  val _ = check "intro again in a theory after rule del: two notes of mon more"
    (length added = 2);
  val _ = check "intro again in a theory after rule del: fI2 as its note has it, the tag"
    (added_as fI2_note true);
  val _ = check "intro again in a theory after rule del: nI2 as its note has it, no tag"
    (added_as nI2_note false);
\<close>

text \<open>A rule with the tag whose copy at an instance in a concept is withheld: the template rule
  has the concept premise where it stands in forward format, and its instance at a fact with a
  premise has that premise there\<close>

concept 'a ws = wc :: "'a set" + wm :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a wg = "'a ws" + wi :: "'a \<Rightarrow> 'a"

consts wP :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
axiomatization where wP_ws: "ws S \<Longrightarrow> x \<in> ws.wc S \<Longrightarrow> wP x x"

lemma (in ws) tD [forward_format, dest]: "x \<in> wc \<Longrightarrow> wP x x"
  by (rule wP_ws[OF ws_axiom])

concept_instance (in wg) sub: wg
  where wc = H (transparent) wm = wm (transparent) wi = wi (transparent)
  if subset: "H \<subseteq> wc"
  for H :: "'a set"
  .

axiomatization tM :: "nat wg" and tF :: "nat set" where tQ: "finite tF \<Longrightarrow> wg (wg.sub tM tF)"

template_instantiation tQ

ML \<open>
  val ctxt = \<^context>;
  val _ = check "the template rule of ws.tD: trigger 2"
    (Template_Rules.rules_of (Context.Proof ctxt)
      |> exists (fn {binding, trigger, ...} => Binding.long_name_of binding = "ws.tD" andalso trigger = 2));
  val _ = check "tQ.ws.tD: finite tF behind x in tF"
    (Thm.prop_of @{thm tQ.ws.tD} aconv schematic_prop ctxt "?x \<in> tF \<Longrightarrow> finite tF \<Longrightarrow> wP ?x ?x");
  val ctxt' = fixed [("x", \<^typ>\<open>nat\<close>)] ctxt;
  val _ = check "drule tQ.ws.tD: finite tF left"
    (case subgoals (run ctxt' [] "drule tQ.ws.tD" ["x \<in> tF \<Longrightarrow> Q x"]) of
      p :: _ => Logic.strip_assums_concl p aconv \<^prop>\<open>finite tF\<close>
    | [] => false);
\<close>

text \<open>The note that a host gets at an instance with a condition in a concept, with the tag: the
  filled premise and concept t in front, the major premise behind them.  Its copies have the
  premises of the place behind the major premise and in front of concept t, at a fact with a
  premise, at an instance with a condition and at a view, also where the copy has lost a major
  premise; the copy at the view declared again in the block of the view's host is a note of the
  host\<close>

concept 'a bm = bc :: "'a set" + bo :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + bt :: bool

consts bP :: "'a \<Rightarrow> bool"
axiomatization where bP_all: "bP x"

lemma (in bm) bfC [consumes 1, case_names sq, forward_format, concept_export]:
  "x \<in> bc \<Longrightarrow> (bP (bo x x) \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: bP_all)
lemma (in bm) bfD [consumes 2, case_names sq, forward_format, concept_export]:
  "x \<in> bc \<Longrightarrow> bt \<Longrightarrow> (bP (bo x x) \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast intro: bP_all)

concept_instance (in bm) bsub: bm where bc = H (transparent) bo = bo (transparent) bt = bt (transparent)
  if hs: "H \<subseteq> bc"
  for H :: "'a set"
  .

concept_instance bq: "nat bm" where bc = "Od" (transparent) bo = "(+)" (transparent)
  bt = "True" (transparent)
  if c: "Cnd"
  .

axiomatization B :: "nat \<Rightarrow> nat bm" where hB: "0 < n \<Longrightarrow> bm (B n)"

lemma
  fixes n y :: nat and L :: "nat set"
  shows True
proof -
  use_concept U: "0 < n \<Longrightarrow> bm (B n)"
    by (rule hB)
  ML_val \<open>
    val ctxt = \<^context>;
    (*at a fact with a premise that is no concept fact*)
    val th = @{thm U.bm.bsub.bm.bfC};
    val _ = check "U.bm.bsub.bm.bfC: x in H, 0 < n, concept (bm.bsub (B n) H), the case"
      (Pattern.equiv \<^theory> (Thm.prop_of th, schematic_prop ctxt
          "\<lbrakk>?x \<in> ?H; 0 < n; concept (bm.bsub (B n) ?H); bP (bm.bo (B n) ?x ?x) \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P") andalso
        Rule_Cases.is_forward_format th);
    val y_L = assumed ctxt "y \<in> L";
    val st = run ctxt [y_L] "cases rule: U.bm.bsub.bm.bfC" ["Q (y::nat) :: bool"];
    val _ = check "cases rule: U.bm.bsub.bm.bfC with y in L alone: 0 < n second, the case sq"
      ((case subgoals st of [_, p, _] => p aconv \<^prop>\<open>0 < n\<close> | _ => false) andalso
        case_names st = ["sq"]);
    val _ = check "U.bm.bsub.bm.bfC[OF y in L]: 0 < n, then concept (bm.bsub (B n) L)"
      (case Thm.prems_of (th OF [y_L]) of
        p :: q :: _ =>
          p aconv \<^prop>\<open>0 < n\<close> andalso q aconv \<^prop>\<open>concept (bm.bsub (B n) L)\<close>
      | _ => false);
  \<close>
  show ?thesis ..
qed

concept 'a hb = W: "'a bm" + g :: "'a \<Rightarrow> 'a"

ML \<open>
  val ctxt = \<^context>;
  (*at an instance with a condition, q concept bq*)
  val th = @{thm bq.bm.bsub.bm.bfC};
  val _ = check "bq.bm.bsub.bm.bfC: x in H, concept bq, concept (bm.bsub bq H), the case"
    (Pattern.equiv \<^theory> (Thm.prop_of th, schematic_prop ctxt
      "\<lbrakk>?x \<in> ?H; concept bq; concept (bm.bsub bq ?H); bP (?x + ?x) \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P"));
  val _ = check_get ctxt "bq.bm.bsub.bm.bfC" th
    {positions = [2, 3], consumes = 3, own_consumes = 1, cases = ["sq"]};
  (*the same with a major premise that is True at bq: the copy keeps one major premise*)
  val th = @{thm bq.bm.bsub.bm.bfD};
  val _ = check "bq.bm.bsub.bm.bfD: x in H, concept bq, concept (bm.bsub bq H), the case"
    (Pattern.equiv \<^theory> (Thm.prop_of th, schematic_prop ctxt
      "\<lbrakk>?x \<in> ?H; concept bq; concept (bm.bsub bq ?H); bP (?x + ?x) \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P"));
  val _ = check_get ctxt "bq.bm.bsub.bm.bfD" th
    {positions = [2, 3], consumes = 3, own_consumes = 1, cases = ["sq"]};
  (*at a view, q hb ?S*)
  val th = @{thm hb.W.bm.bsub.bm.bfC};
  val _ = check "hb.W.bm.bsub.bm.bfC: hb ?S second, concept (bm.bsub (hb.W ?S) H) third, the tag"
    ((case Thm.prems_of th of
      [_, q, _, _] => is_concept_goal ctxt \<^const_name>\<open>hb\<close> q
    | _ => false) andalso Concept.concept_positions ctxt th = [2, 3] andalso
      Rule_Cases.is_forward_format th);
\<close>

declare (in hb) hb.W.bm.bsub.bm.bfC [elim]

ML \<open>
  (*an own note of hb: the copy with its first concept premise in front, the tag*)
  val _ = check "hb.W.bm.bsub.bm.bfC [elim] in the block of hb: an own note, hb ?S in front, the tag"
    (Concept_Import.notes_of \<^theory> \<^const_name>\<open>hb\<close>
      |> exists (fn {rule, origin, sources, ...}: note =>
        is_none origin andalso exists (fn src => #1 (Token.name_of_src src) = "HOL.elim") sources andalso
          Thm.eq_thm_prop (rule, Drule.rearrange_prems [1] @{thm hb.W.bm.bsub.bm.bfC}) andalso
          Rule_Cases.is_forward_format rule));
\<close>

end
