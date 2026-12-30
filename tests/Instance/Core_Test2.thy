(*tests of what is added to the first increment of the core of concept_instance*)
theory Core_Test2
  imports Core_Test
begin

concept 'a comm_group = "'a group"
  + assumes comm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"


section \<open>The term after =\<close>

text \<open>All fields from a structure of the same type, and the type argument of the concept from
  it.  The concept is a refinement: what it says of its parent is said of the source, group zg,
  which the second stage proves by the fact of zg; the user gets the axiom of the refinement
  itself.\<close>

concept_instance zadd: comm_group = zg (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  apply (tactic \<open>without "Core_Test2.zadd"\<close>)
  by (auto simp: algebra_simps)

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>zadd\<close> = \<^typ>\<open>int group\<close>);
\<close>

lemma "comm_group zadd" by (rule zadd)
lemma "group.inv zadd = uminus" by simp
lemma "monoid.carrier (group.monoid zadd) = UNIV" by simp

text \<open>The same on a concept that owns its type, where the source is known to be a group: the
  goal at the top is closed from group zg, and nothing is left.\<close>

concept_instance zg3: group = zg (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

lemma "group zg3" by (rule zg3)
lemma "group.inv zg3 = uminus" by simp

text \<open>A term of the type of the major parent, with a clause for the field that it lacks.\<close>

concept_instance zg4: group = zint (transparent)
  where inv = "uminus" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by simp_all

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>zg4\<close> = \<^typ>\<open>int group\<close>);
\<close>

lemma "group zg4" by (rule zg4)
lemma "group.monoid zg4 = zint" by simp

text \<open>The same written as the clause others.\<close>

concept_instance zg5: group
  where others = zint (transparent)  inv = "uminus" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by simp_all

lemma "group.monoid zg5 = zint" by simp

text \<open>A term of the type of a concept below: its fields of the same paths.  The source is
  group.monoid zg, a monoid by the rule of the view: nothing is left.\<close>

concept_instance zm2: monoid = zg (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>zm2\<close> = \<^typ>\<open>int monoid\<close>);
\<close>

lemma "monoid.mult zm2 = (+)" by simp

text \<open>With a parameter whose type the term gives.  The goal at the top is closed from group G,
  which the condition gives: nothing is left.\<close>

concept_instance copy: group = G (transparent)
  if G: "'a group"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>copy\<close> = \<^typ>\<open>'a group \<Rightarrow> 'a group\<close>);
\<close>

lemma "group (copy G) \<longleftrightarrow> group G" by (rule copy)


section \<open>A part taken from an instance, by an instance with a condition\<close>

text \<open>The equation of the part with its source has the premise concept (cond b), which the
  context of the obligation proves: the part is said of the source.\<close>

concept_instance cond: "int group"
  where monoid = zint (transparent)  inv = "uminus" (transparent)
  if c: "b \<or> \<not> b"
  for b :: bool
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by simp_all

lemma "concept (cond p) \<Longrightarrow> group.monoid (cond p) = zint" by simp


section \<open>A term that gives the fields and is a condition\<close>

text \<open>All fields from the term after =, whose concept fact is an if clause.  The goal is said
  of the term, and the context assumes just that: nothing is left.\<close>

concept_instance (in group) part: group = "group.sub \<S> H" (transparent)
  if subgroup: "group.sub \<S> H" and extra: "H \<noteq> {}"
  for H :: "'a set"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  .

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (const_type thy \<^const_name>\<open>group.part\<close> =
      \<^typ>\<open>'a group \<Rightarrow> 'a set \<Rightarrow> 'a group\<close>);
  val _ =
    \<^assert> (destruction_names thy \<^const_name>\<open>group.part\<close> =
      ["ambient", "subgroup", "extra"]);
  (*the instance equals the term, under the one premise that it holds: the type layer has
    the implication from the instance to the term*)
  val whole = the (Concept_Type.source_equation \<^context> \<^term>\<open>group.part G H\<close>);
  val _ = \<^assert> (Thm.nprems_of whole = 1);
\<close>

lemma "concept (group.part G H) \<Longrightarrow> group (group.sub G H)" by (rule group.part.subgroup)
lemma "concept (group.part G H) \<Longrightarrow> H \<noteq> {}" by (rule group.part.extra)
text \<open>The condition subgroup gives the predicate of the host, by the fact of
  group.sub: the table of premises is without the host, and so are the equivalence and the
  rule.  The destruction lemma ambient is there as ever.\<close>
lemma "group (group.part G H) \<longleftrightarrow> group (group.sub G H) \<and> H \<noteq> {}"
  by (rule group.part)
lemma "concept (group.part G H) \<Longrightarrow> group G" by (rule group.part.ambient)
lemma "monoid.carrier (group.monoid (group.part G H)) = H" by simp

text \<open>A global instance without parameters, the type argument of the concept from the term.\<close>

concept_instance zalias: group = zg (transparent)
  if g: zg
  .

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>zalias\<close> = \<^typ>\<open>int group\<close>);
  val _ = \<^assert> (destruction_names thy \<^const_name>\<open>zalias\<close> = ["g"]);
\<close>

lemma "group zalias \<longleftrightarrow> group zg" by (rule zalias)
lemma "group.inv zalias = uminus" by simp

text \<open>The condition is read of the head of the term: zadd is declared of comm_group, though
  its type is that of a group.\<close>

concept_instance zc2: comm_group = zadd (transparent)
  if g: zadd
  .

lemma "comm_group zc2 \<longleftrightarrow> comm_group zadd" by (rule zc2)

text \<open>A term of the type of a concept below: the instance is the term under the view.  What
  is said of that has the rule of the view, whose premise is the condition: the second stage
  proves it, and nothing is left.\<close>

concept_instance under: monoid = "group.sub G H" (transparent)
  if h: "group.sub G H"
  for G H
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (const_type thy \<^const_name>\<open>under\<close> =
      \<^typ>\<open>'a group \<Rightarrow> 'a set \<Rightarrow> 'a monoid\<close>);
  val whole = the (Concept_Type.source_equation \<^context> \<^term>\<open>under G H\<close>);
  val _ = \<^assert> (Thm.nprems_of whole = 1);
\<close>

lemma "monoid (under G H) \<longleftrightarrow> group (group.sub G H)" by (rule under)
lemma "monoid.carrier (under G H) = H" by simp

text \<open>Two conditions on structures with the same fields, one of them giving the fields.\<close>

concept_instance twice: monoid = zint (transparent)
  if a: zint and b: "group.monoid zg"
  .

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (destruction_names thy \<^const_name>\<open>twice\<close> = ["a", "b"]);
\<close>

lemma "monoid twice \<longleftrightarrow> monoid zint \<and> monoid (group.monoid zg)" by (rule twice)


section \<open>More shapes of a declaration\<close>

text \<open>A for variable without a type: the clauses and the condition give it.\<close>

concept_instance capped2: monoid
  where carrier = "{0..n}" (transparent)  mult = "max" (transparent)  one = "0 :: int" (transparent)
  if nonneg: "0 \<le> n"
  for n
  using nonneg by (auto simp: max_def)

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>capped2\<close> = \<^typ>\<open>int \<Rightarrow> int monoid\<close>);
\<close>

text \<open>A parameter and no condition: on the name is the fact itself, a safe introduction
  rule.\<close>

concept_instance shifted: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  for k :: nat
  by (auto simp: algebra_simps)

lemma "monoid (shifted k)" by (rule shifted)
lemma "monoid (shifted k)" by safe

text \<open>A condition and no parameter.\<close>

concept_instance trivially: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  if c: "True"
  by (auto simp: algebra_simps)

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (destruction_names thy \<^const_name>\<open>trivially\<close> = ["c"]);
\<close>

lemma "monoid trivially \<longleftrightarrow> True" by (rule trivially)

text \<open>In a concept, a structure by an if clause: the host, then that structure, then the
  for variable.\<close>

concept_instance (in group) other: monoid
  where carrier = "monoid.carrier K" (transparent)  mult = "monoid.mult K" (transparent)  one = "monoid.one K" (transparent)
  if K: "'a monoid"
  for tag :: nat
  using K by (auto simp: monoid.closed monoid.assoc)

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (const_type thy \<^const_name>\<open>group.other\<close> =
      \<^typ>\<open>'a group \<Rightarrow> 'a monoid \<Rightarrow> nat \<Rightarrow> 'a monoid\<close>);
  val _ = \<^assert> (destruction_names thy \<^const_name>\<open>group.other\<close> = ["ambient", "K"]);
\<close>

text \<open>The rule of an instance in a concept with conditions is not a safe introduction rule:
  safe steps do nothing on its conclusion; on that of an instance without a condition they
  do.\<close>

ML \<open>
  fun safe_steps ctxt prop = is_some (Seq.pull (safe_tac ctxt (Goal.init (Thm.cterm_of ctxt prop))));
  val _ = \<^assert> (not (safe_steps \<^context> \<^prop>\<open>group (group.sub G H)\<close>));
  val _ = \<^assert> (safe_steps \<^context> \<^prop>\<open>group (group.same G)\<close>);
  (*a condition makes the rule unsafe, also an if clause that states the source (zalias)*)
  val _ = \<^assert> (not (safe_steps \<^context> \<^prop>\<open>group zalias\<close>));
\<close>

text \<open>A part taken from a parameter of which an if clause says a concept: the type layer
  has the implication from the instance to the parameter.\<close>

concept 'a pointed = "'a monoid" + pt :: 'a + assumes pt_in: "pt \<in> carrier"

concept_instance at_one: "'a pointed"
  where monoid = K (transparent)  pt = "monoid.one K" (transparent)
  if K: "'a monoid"
  using K by (auto simp: monoid.closed monoid.assoc)

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (exists (is_some o #forward) (sources thy \<^const_name>\<open>at_one\<close>));
\<close>

lemma "concept (at_one K) \<Longrightarrow> pointed.monoid (at_one K) = K" by simp

text \<open>A value of the type of a concept below, where the declaration leaves a type open: the
  type layer puts it under the view.\<close>

concept 'a holder = carrier :: "'a set" + part: "'a monoid" where carrier = carrier

concept_instance held: holder
  where carrier = "UNIV :: int set" (transparent)  part = zg (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>held\<close> = \<^typ>\<open>int holder\<close>);
  (*an instance in holder by the name of its view part, in the theory of the concept, where the
    full names would be the same: refused before Isabelle complains of the second constant*)
  val _ =
    check
      (complaint thy ("concept_instance (in holder) part: monoid" ^ fields))
      "The constant name \"part\" is already bound to the constant holder.part";
\<close>

text \<open>A where clause that gives a field by a term written eta-long gives that field all the
  same: an instance may give the view as a whole, and where_clauses has the field as it is
  read.\<close>

concept 'a eta_holder = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  + part: "'a monoid" where carrier = carrier  mult = "\<lambda>x y. mult x y"

concept_instance eta_held: eta_holder
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  part = zint (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val S = Free ("\<S>", \<^typ>\<open>'a eta_holder\<close>);
  val _ =
    \<^assert> (Concept_Type.where_clauses \<^theory> \<^type_name>\<open>eta_holder\<close> =
      [("part",
        [(["carrier"],
          Const (\<^const_name>\<open>eta_holder.carrier\<close>, \<^typ>\<open>'a eta_holder \<Rightarrow> 'a set\<close>) $ S),
         (["mult"],
          Const (\<^const_name>\<open>eta_holder.mult\<close>, \<^typ>\<open>'a eta_holder \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $ S)])]);
\<close>


section \<open>Equations of rewrites\<close>

definition dbl :: "'a monoid \<Rightarrow> 'a \<Rightarrow> 'a"
  where "dbl M x = monoid.mult M x x"

ML \<open>
  (*n subgoals have the premise that a concept holds of a structure*)
  fun under n ctxt st =
    let
      val thy = Proof_Context.theory_of ctxt;
      fun concept_premise goal =
        Logic.strip_assums_hyp goal |> exists (fn prem =>
          (case try HOLogic.dest_Trueprop prem of
            SOME (Const (c, _) $ _) => is_some (Concept_Package.get_concept thy c)
          | _ => false));
    in
      if Thm.prop_of st aconv Thm.prop_of (Goal.protect 0 Drule.dummy_thm) then all_tac st
      else if length (filter concept_premise (Thm.prems_of st)) = n then all_tac st
      else error "Unexpected premises"
    end;
\<close>

text \<open>After the axioms, each equation under the fact of the instance.  The equations are
  stored without a premise for an instance without a condition, as rewrite rules of simp and
  of the selector Simpset, by their own names and together by the name rewrites.\<close>

concept_instance zr: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites d: "dbl zr x = 2 * x" and "dbl zr 0 = 0"
  apply (tactic \<open>left (5, 0) \<^context>\<close>)
  apply (tactic \<open>under 2 \<^context>\<close>)
  by (auto simp: algebra_simps dbl_def)

lemma "dbl zr y = 2 * y" by (rule zr.d)
lemma "dbl zr 5 = 10" by simp

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (length (Global_Theory.get_thms thy "Core_Test2.zr.rewrites") = 2);
  val _ =
    \<^assert> (Thm.term_of (Thm.rhs_of (Concept_Type.selector_conv \<^context> \<^cterm>\<open>dbl zr 5\<close>))
      aconv \<^term>\<open>2 * (5 :: int)\<close>);
\<close>

text \<open>For an instance with a condition the stored equation has the premise that the
  instance holds.\<close>

concept_instance capr: monoid
  where carrier = "{0..n}" (transparent)  mult = "max" (transparent)  one = "0" (transparent)
  rewrites d: "dbl (capr n) x = x"
  if nonneg: "0 \<le> n"
  for n :: int
  using nonneg by (auto simp: max_def dbl_def)

lemma "concept (capr n) \<Longrightarrow> dbl (capr n) y = y" by (rule capr.d)

text \<open>The names of an equation and of a condition are bound where they are written; those that
  the package makes, at the name of the instance.\<close>

ML \<open>
  val thy = \<^theory>;
  fun fact_line name =
    Position.line_of (Name_Space.the_entry_pos (Global_Theory.fact_space thy)
      (Global_Theory.intern_fact thy name));
  fun lines_below c n =
    Option.map (fn l => l + n)
      (Position.line_of (Name_Space.the_entry_pos (Sign.const_space thy) c));
  val _ = \<^assert> (fact_line "capr.d" = lines_below \<^const_name>\<open>capr\<close> 2);
  val _ = \<^assert> (fact_line "capr.nonneg" = lines_below \<^const_name>\<open>capr\<close> 3);
  val _ = \<^assert> (fact_line "capr.rewrites" = lines_below \<^const_name>\<open>capr\<close> 0);
  val _ = \<^assert> (fact_line "capr.of_concept" = lines_below \<^const_name>\<open>capr\<close> 0);
\<close>

text \<open>An equation whose two sides are the same once the part is said of its source is
  left out: no obligation, no name.\<close>

concept_instance zg7: "int group"
  where monoid = zr (transparent)  inv = "uminus" (transparent)
  rewrites r: "dbl (group.monoid zg7) x = dbl zr x"
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by simp_all

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (is_none (try (Global_Theory.get_thms thy) "Core_Test2.zg7.r"));
  val _ = \<^assert> (is_none (try (Global_Theory.get_thms thy) "Core_Test2.zg7.rewrites"));
\<close>

text \<open>The same where the equation of the part with its source needs the implication from
  the instance to a parameter, which the type layer gets only after the proof: it is assumed
  while the equations are read.  In the obligation the part is said of K, which the second
  stage proves by the condition; the user gets that the point is in the carrier.\<close>

concept_instance at_one2: "'a pointed"
  where monoid = K (transparent)  pt = "monoid.one K" (transparent)
  rewrites r: "dbl (pointed.monoid (at_one2 K)) x = dbl K x"
  if K: "'a monoid"
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  using K by simp

text \<open>The left side of a stored equation has the part said of its source: there the
  equation meets what simp makes of a term.\<close>

concept_instance zg8: "int group"
  where monoid = zint (transparent)  inv = "uminus" (transparent)
  rewrites k: "dbl (group.monoid zg8) x = 2 * x"
  apply (tactic \<open>left (2, 0) \<^context>\<close>)
  by (simp_all add: dbl_def)

lemma "dbl zint y = 2 * y" by (rule zg8.k)
lemma "dbl (group.monoid zg8) 3 = 6" by simp


text \<open>An instance with a type variable that no parameter has: an equation is read with the
  constant at the type that it has in the obligation, so the condition proves it, and the
  stored equation speaks of one type.\<close>

definition fin_car :: "'a monoid \<Rightarrow> bool"
  where "fin_car M \<longleftrightarrow> finite (monoid.carrier M)"

concept_instance fin: "'a set monoid"
  where carrier = "UNIV" (transparent)  mult = "(\<union>)" (transparent)  one = "{}" (transparent)
  rewrites c: "fin_car fin = True"
  if f: "finite (UNIV :: 'a set)"
  using f by (auto simp: fin_car_def Finite_Set.finite_set)

ML \<open>
  val _ = \<^assert> (length (Term.add_tvars (Thm.prop_of @{thm fin.c}) []) = 1);
\<close>

text \<open>Attributes written on an equation are applied to it.\<close>

named_theorems eqs

concept_instance zr3: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites d [eqs]: "dbl zr3 x = 2 * x" and e [simp]: "dbl zr3 0 = 0"
  by (auto simp: algebra_simps dbl_def)

ML \<open>
  val _ =
    \<^assert> (map Thm.prop_of (Named_Theorems.get \<^context> \<^named_theorems>\<open>eqs\<close>) =
      [Thm.prop_of @{thm zr3.d}]);
  val _ = \<^assert> (length @{thms zr3.rewrites} = 2);
\<close>

text \<open>The attributes of an equation are evaluated once in the context of the obligation
  (CONCEPT_DESIGN_A_DECLARATION.md 7.5), on the equation as it is proved there: one that changes
  it acts before it is stored, and before the premise concept of the instance is put in front,
  so OF fills the equation's own premise.  The others keep their arguments, read there, which
  leave with the equation: the parameter n becomes ?n in both.  The attribute recorded keeps the
  term that it is given with the theorem that it is applied to; recorded_fact keeps the
  proposition of the fact that it is given.\<close>

ML \<open>
  structure Recorded = Generic_Data
  (
    type T = (term * term) list;
    val empty = [];
    val merge = Library.merge (op =);
  );
  structure Recorded_Fact = Generic_Data
  (
    type T = term list;
    val empty = [];
    val merge = Library.merge (op aconv);
  );
  fun schematic_prop ctxt =
    Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt);
\<close>

attribute_setup recorded =
  \<open>Args.term >> (fn t =>
    Thm.declaration_attribute (fn th => Recorded.map (cons (t, Thm.prop_of th))))\<close>

attribute_setup recorded_fact =
  \<open>Attrib.thm >> (fn fact =>
    Thm.declaration_attribute (K (Recorded_Fact.map (cons (Thm.prop_of fact)))))\<close>

concept_instance capped3: monoid
  where carrier = "{0..n}" (transparent)  mult = "max" (transparent)  one = "0 :: int" (transparent)
  rewrites p [OF TrueI, recorded "capped3 n"]: "True \<Longrightarrow> dbl (capped3 n) 0 = 0"
  if nonneg: "0 \<le> n"
  for n
  using nonneg by (auto simp: max_def dbl_def)

ML \<open>
  val thy = \<^theory>;
  val capped3_n = \<^Const>\<open>capped3\<close> $ Var (("n", 0), \<^typ>\<open>int\<close>);
  val _ =
    \<^assert> (Thm.prop_of @{thm capped3.p} aconv
      schematic_prop \<^context> "concept (capped3 ?n) \<Longrightarrow> dbl (capped3 ?n) 0 = 0");
  val _ =
    \<^assert> (Recorded.get (Context.Theory thy) =
      [(capped3_n, Thm.prop_of @{thm capped3.p})]);
\<close>

text \<open>A declaration written before a rule attribute acts on the equation before it is changed:
  evaluation splits it off, and the equation that is bound, in rewrites, in the selector Simpset
  and in the completion, is the one after OF.  The same for an equation without a name.\<close>

concept_instance capped5: monoid
  where carrier = "{0..n}" (transparent)  mult = "max" (transparent)  one = "0 :: int" (transparent)
  rewrites p [recorded "capped5 n", OF TrueI]: "True \<Longrightarrow> dbl (capped5 n) 0 = 0"
    and [recorded "capped5 n", OF TrueI]: "True \<Longrightarrow> dbl (capped5 n) n = n"
  if nonneg: "0 \<le> n"
  for n
  using nonneg by (auto simp: max_def dbl_def)

ML \<open>
  val ctxt = \<^context>;
  val after_OF =
    map (schematic_prop ctxt)
      ["concept (capped5 ?n) \<Longrightarrow> dbl (capped5 ?n) 0 = 0",
       "concept (capped5 ?n) \<Longrightarrow> dbl (capped5 ?n) ?n = ?n"];
  val _ = \<^assert> (Thm.prop_of @{thm capped5.p} aconv hd after_OF);
  val _ = \<^assert> (eq_list (op aconv) (map Thm.prop_of @{thms capped5.rewrites}, after_OF));
  val _ =
    \<^assert> (eq_list (op aconv)
      (map #2 (take 2 (Recorded.get (Context.Theory \<^theory>))),
       rev (map (schematic_prop ctxt)
        ["concept (capped5 ?n) \<Longrightarrow> True \<Longrightarrow> dbl (capped5 ?n) 0 = 0",
         "concept (capped5 ?n) \<Longrightarrow> True \<Longrightarrow> dbl (capped5 ?n) ?n = ?n"])));
\<close>

lemma "concept (capped5 2) \<Longrightarrow> dbl (capped5 2) 2 = 2" by simp

text \<open>An argument names the instance at the type that it has in the equation: on an instance
  with a type variable that no parameter has, the argument and the stored equation have the
  same type variable.\<close>

concept_instance fin2: "'a set monoid"
  where carrier = "UNIV" (transparent)  mult = "(\<union>)" (transparent)  one = "{}" (transparent)
  rewrites c [recorded "fin2"]: "fin_car fin2 = True"
  if f: "finite (UNIV :: 'a set)"
  using f by (auto simp: fin_car_def Finite_Set.finite_set)

ML \<open>
  val (term, prop) = hd (Recorded.get (Context.Theory \<^theory>));
  val _ = \<^assert> (prop aconv Thm.prop_of @{thm fin2.c});
  val _ = \<^assert> (Term.add_tvars term [] = Term.add_tvars prop []);
\<close>

text \<open>A parameter of the instance cannot be given a value by an attribute on the equation: it
  is fixed in the context of the obligation.  The stored equation is instantiated after the
  declaration instead.\<close>

ML \<open>
  val text =
    complaint \<^theory>
      "concept_instance capped4: monoid\n\
      \  where carrier = \"{0..n}\" (transparent)  mult = \"max\" (transparent)  one = \"0 :: int\" (transparent)\n\
      \  rewrites q [where n = 1]: \"dbl (capped4 n) 0 = 0\"\n\
      \  if nonneg: \"0 \<le> n\"  for n\n\
      \  using nonneg by (auto simp: max_def dbl_def)";
  val _ = check text "No such variable in theorem: \"?n\"⌂";
\<close>

lemma "concept (capped3 1) \<Longrightarrow> dbl (capped3 1) 0 = 0"
  by (rule capped3.p[where n = 1])

text \<open>In the block of a concept, the rest of the block has what the instance declares: its
  rule, and its equations in the selector Simpset.\<close>

definition tw :: "'a monoid \<Rightarrow> 'a \<Rightarrow> 'a"
  where "tw M x = monoid.mult M x x"

context group begin
ML \<open>
  (*what the selector Simpset makes of a term on tw*)
  fun tw_form ctxt =
    Thm.term_of (Thm.rhs_of
      (Concept_Type.selector_conv ctxt \<^cterm>\<open>tw (group.monoid \<S>) x\<close>));
  val _ = \<^assert> (tw_form \<^context> aconv \<^term>\<open>tw (group.monoid \<S>) x\<close>);
\<close>
concept_instance same2: "'a group"
  where monoid = "\<S>" (transparent)  inv = "group.inv \<S>" (transparent)
  rewrites t: "tw (group.monoid (group.same2 \<S>)) x = monoid.mult (group.monoid \<S>) x x"
  by (simp_all add: monoid.closed monoid.assoc group.inv_closed group.l_inv group_axiom
    group.monoid[OF group_axiom] tw_def)
lemma "group (group.same2 \<S>)" by safe
ML \<open>
  val _ = \<^assert> (tw_form \<^context> aconv \<^term>\<open>monoid.mult (group.monoid \<S>) x x\<close>);
\<close>
end

text \<open>The stored equation has the one premise concept of the instance, though the part on
  its left side is said of its source under what the block assumes.\<close>
ML \<open>
  val _ = \<^assert> (Thm.nprems_of @{thm group.same2.t} = 1);
  val _ = \<^assert> (null (Thm.hyps_of @{thm group.same2.t}));
\<close>
lemma "concept (group.same2 G) \<Longrightarrow> tw (group.monoid G) x = monoid.mult (group.monoid G) x x"
  by (rule group.same2.t)

text \<open>A constant for each instance below: the equation of same2 is in the selector Simpset, where a
  second one on tw would be redundant.\<close>

definition tw3 :: "'a monoid \<Rightarrow> 'a \<Rightarrow> 'a" where "tw3 M x = monoid.mult M x x"
definition tw4 :: "'a monoid \<Rightarrow> 'a \<Rightarrow> 'a" where "tw4 M x = monoid.mult M x x"
definition tw5 :: "'a monoid \<Rightarrow> 'a \<Rightarrow> 'a" where "tw5 M x = monoid.mult M x x"

text \<open>In the block, an argument of an attribute on an equation is read as the block reads it:
  \<S> is the structure of the block, which the obligation of the instance fixes.  It leaves
  with the equation, as ?\<S>; the block declares the same pair as the theory.\<close>

context group begin
concept_instance same3: "'a group"
  where monoid = "\<S>" (transparent)  inv = "group.inv \<S>" (transparent)
  rewrites t [recorded "group.inv \<S>"]:
    "tw3 (group.monoid (group.same3 \<S>)) x = monoid.mult (group.monoid \<S>) x x"
  by (simp_all add: monoid.closed monoid.assoc group.inv_closed group.l_inv group_axiom
    group.monoid[OF group_axiom] tw3_def)
ML \<open>
  val in_block = hd (Recorded.get (Context.Proof \<^context>));
\<close>
end

ML \<open>
  val stored = Thm.prop_of @{thm group.same3.t};
  val (term, prop) = hd (Recorded.get (Context.Theory \<^theory>));
  val _ = \<^assert> (prop aconv stored andalso (term, prop) = in_block);
  (*the argument is group.inv ?S, with the variable of the stored equation*)
  val _ =
    (case term of
      Const (c, _) $ (v as Var _) =>
        \<^assert> (c = \<^const_name>\<open>group.inv\<close> andalso Term.exists_subterm (equal v) stored)
    | _ => \<^assert> false);
\<close>

text \<open>An attribute that turns the equation round acts before it is stored: the arguments of the
  head of the left side that it makes are rewritten as those of any equation are, so that simp
  meets it on the terms that it makes.\<close>

context group begin
concept_instance same4: "'a group"
  where monoid = "\<S>" (transparent)  inv = "group.inv \<S>" (transparent)
  rewrites t [symmetric]:
    "monoid.mult (group.monoid \<S>) x x = tw4 (group.monoid (group.same4 \<S>)) x"
  by (simp_all add: monoid.closed monoid.assoc group.inv_closed group.l_inv group_axiom
    group.monoid[OF group_axiom] tw4_def)
end

ML \<open>
  val (lhs, _) =
    HOLogic.dest_eq (HOLogic.dest_Trueprop
      (Logic.strip_imp_concl (Thm.prop_of @{thm group.same4.t})));
  (*tw4 (group.monoid ?S) ?x, not tw4 (group.monoid (group.same4 ?S)) ?x*)
  val _ =
    (case lhs of
      Const (c, _) $ (Const (v, _) $ Var _) $ _ =>
        \<^assert> (c = \<^const_name>\<open>tw4\<close> andalso v = \<^const_name>\<open>group.monoid\<close>)
    | _ => \<^assert> false);
\<close>

lemma "concept (group.same4 G) \<Longrightarrow> tw4 (group.monoid G) x = monoid.mult (group.monoid G) x x"
  by (simp only: group.same4.t)

text \<open>A fact as an argument leaves by the rule for existing facts: the assumption of the block,
  its only hyp, comes back as its premise once, though the instance has a condition of its own.
  A condition of the instance leaves as the equation does: as its destruction lemma.  The block
  declares the same as the theory.\<close>

context group begin
concept_instance same5: "'a group"
  where monoid = "\<S>" (transparent)  inv = "group.inv \<S>" (transparent)
  rewrites t [recorded_fact fin, recorded_fact group_axiom]:
    "tw5 (group.monoid (group.same5 \<S>)) x = monoid.mult (group.monoid \<S>) x x"
  if fin: "finite (monoid.carrier (group.monoid \<S>))"
  by (simp_all add: monoid.closed monoid.assoc group.inv_closed group.l_inv group_axiom
    group.monoid[OF group_axiom] tw5_def)
ML \<open>
  val facts_in_block = take 2 (Recorded_Fact.get (Context.Proof \<^context>));
\<close>
end

ML \<open>
  val (fact, condition) = (case Recorded_Fact.get (Context.Theory \<^theory>) of
    a :: b :: _ => (a, b) | _ => raise Fail "two facts recorded");
  val _ = \<^assert> (eq_list (op aconv) ([fact, condition], facts_in_block));
  val _ = \<^assert> (condition aconv Thm.prop_of @{thm group.same5.fin});
  (*group ?S ==> group ?S*)
  val _ =
    (case Logic.strip_imp_prems fact of
      [A] =>
        \<^assert> (A aconv Logic.strip_imp_concl fact andalso
          (case HOLogic.dest_Trueprop A of
            Const (c, _) $ Var _ => c = \<^const_name>\<open>group\<close>
          | _ => false))
    | _ => \<^assert> false);
\<close>

text \<open>A part given by a structure of a concept further down the major chain, where the type
  argument of the concept is not written: it comes from that structure.\<close>

concept_instance zp: pointed
  where monoid = zg (transparent)  pt = "0" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ = \<^assert> (const_type \<^theory> \<^const_name>\<open>zp\<close> = \<^typ>\<open>int pointed\<close>);
\<close>

typedecl tt

text \<open>A concept that has no component at a path of group's.\<close>

concept 'a only_tag = tag :: 'a


section \<open>The complaints\<close>

ML \<open>
  val thy = \<^theory>;
  (*the complaint of a declaration after the commands of a text, which open a context*)
  fun error_in opening s = complaint thy (opening ^ "\nconcept_instance " ^ s);
  fun error_of s = complaint thy ("concept_instance " ^ s);
  val fields = " where carrier = \"UNIV :: int set\"  mult = \"(+)\"  one = \"0\"";

  (*others twice: the term after = is the first*)
  val _ = check (error_of "e: group = zint where others = zint  inv = \"uminus\"")
    "The component \"others\" of \"e\" is specified twice⌂";
  val _ = check (error_of "e: group where others = zint  others = zg")
    "The component \"others\" of \"e\" is specified twice⌂";

  (*others in a path, in a header, and as the name of a field (WHERE plan, section 2,
    items 8 and 9)*)
  val _ = check (error_of "e: holder where carrier = \"UNIV :: int set\"  part.others = zint")
    ("The component part: \"int monoid\" of concept \"holder\" has no component named " ^
      "\"others\"⌂\nIts components are \"carrier\", \"mult\", \"one\"");
  val _ = check (complaint thy ("concept 'a ho = carrier :: \"'a set\" + " ^
      "m2: \"'a monoid\" where carrier = carrier  others = carrier"))
    ("The component m2: \"'a monoid\" of concept \"ho\" has no component named " ^
      "\"others\"⌂\nIts components are \"carrier\", \"mult\", \"one\"");
  val _ = check (complaint thy "concept 'a fo = carrier :: \"'a set\" + others :: 'a")
    "Illegal component name \"others\" in concept \"fo\": this name is reserved";

  (*a name that nothing defines is said so, not that fields are missing*)
  val _ = check (error_of "e: group = foo")
    "The assignment of the component \"others\"⌂ uses undefined constant \"foo\"";

  (*a term that is no structure, as the clause others or after =, is refused: its type is no
    concept's, or a type variable.  The mark is at the word others, or at the term after =.
    The components that nothing else gives follow, as where others is not written; the first
    line alone is compared where the types of those print open*)
  fun first_line s = the_default s (Option.map #1 (first_field "\n" s));
  fun check_first actual expected = check (first_line actual) expected;
  (*the components listed after the first line, by their paths*)
  fun listed s =
    (case String.fields (fn c => c = #"\n") (#1 (marks s)) of
      _ :: header :: lines =>
        if header = "These components of \"e\"⌂ are not specified:"
        then map (fn l => the (Option.map #1 (first_field " :: " (unprefix "  " l)))) lines
        else error ("Unexpected text:\n" ^ header)
    | _ => []);
  val group_leaves = ["carrier", "mult", "one", "inv"];
  val no_structure = "e: group where others =\n  \"UNIV :: int set\"";
  val _ = check_first (error_of no_structure)
    ("The component \"others\"⌂ of \"e\" expects a concept type, but the assigned value " ^
      "\"UNIV\" has type \"int set\"");
  val _ = \<^assert> (listed (error_of no_structure) = group_leaves);
  val _ = \<^assert> (places_of (error_of no_structure) = ["1", "1"]);
  val short_form = "e: group =\n  \"UNIV :: int set\"";
  val _ = check_first (error_of short_form)
    ("The component \"others\"⌂ of \"e\" expects a concept type, but the assigned value " ^
      "\"UNIV\" has type \"int set\"");
  val _ = \<^assert> (places_of (error_of short_form) = ["2", "1"]);
  (*the components that the other clauses leave, in full*)
  val _ = check (error_of "e: \"int group\" = \"UNIV :: int set\" where carrier = \"UNIV\"  inv = \"uminus\"")
    (cat_lines
      ["The component \"others\"⌂ of \"e\" expects a concept type, but the assigned value " ^
         "\"UNIV\" has type \"int set\"",
       "These components of \"e\"⌂ are not specified:",
       "  mult :: \"int \<Rightarrow> int \<Rightarrow> int\"",
       "  one :: \"int\""]);
  val _ = check_first (error_of "e: group where others = H for H :: \"'a set\"")
    ("The component \"others\"⌂ of \"e\" expects a concept type, but the assigned value " ^
      "\"H\" has type \"'a set\"");
  (*a type variable, of the sort concept too, is said to be one*)
  val _ = check_first (error_of "e: group where others = K for K :: \"'s::concept\"")
    ("The component \"others\"⌂ of \"e\" expects a concept type, but the assigned value " ^
      "\"K\" has type \"'s\", which is a type variable");
  val _ =
    let val text = first_line (#1 (marks (error_of "e: \"'a monoid\" where others = K for K"))) in
      if String.isPrefix
        ("The component \"others\"⌂ of \"e\" expects a concept type, but the assigned " ^
          "value \"K\" has type \"'") text andalso String.isSuffix "\", which is a type variable" text
      then ()
      else error ("Unexpected text:\n" ^ text)
    end;
  (*a structure whose concept has no component at a path of D's gives D nothing, whatever the
    other clauses give: refused too*)
  val _ = check (error_of "e: \"int group\" = p for p :: \"int only_tag\"")
    (cat_lines
      ["The component \"others\"⌂ of \"e\" expects a concept type that shares a component " ^
         "with \"group\", but the assigned value \"p\" has type \"int only_tag\"",
       "These components of \"e\"⌂ are not specified:",
       "  carrier :: \"int set\"",
       "  mult :: \"int \<Rightarrow> int \<Rightarrow> int\"",
       "  one :: \"int\"",
       "  inv :: \"int \<Rightarrow> int\""]);
  val _ =
    check
      (error_of ("e: \"int group\"" ^ fields ^ "  inv = \"uminus\"  others = p" ^
        " for p :: \"int only_tag\""))
      ("The component \"others\"⌂ of \"e\" expects a concept type that shares a component " ^
        "with \"group\", but the assigned value \"p\" has type \"int only_tag\"");
  (*a constant whose type nothing determines is said so first*)
  val _ = check (error_of "e: group = undefined")
    "The assignment of the component \"others\"⌂ needs a type annotation on the term \"undefined\"";
  (*a type whose constructor is no concept's is refused at once: no annotation makes it one*)
  val _ = check (error_of "e: \"int group\" = \"[]\"")
    (cat_lines
      ["The component \"others\"⌂ of \"e\" expects a concept type, but the assigned value " ^
         "\"[]\" has type \"'a list\"",
       "These components of \"e\"⌂ are not specified:",
       "  carrier :: \"int set\"",
       "  mult :: \"int \<Rightarrow> int \<Rightarrow> int\"",
       "  one :: \"int\"",
       "  inv :: \"int \<Rightarrow> int\""]);
  (*a concept type that shares nothing with D is refused at once too, whatever its type
    arguments; one that shares components is asked for them*)
  val _ = check (error_of "e: \"int group\" = \"undefined :: 'b only_tag\"")
    (cat_lines
      ["The component \"others\"⌂ of \"e\" expects a concept type that shares a component " ^
         "with \"group\", but the assigned value \"undefined\" has type \"'b only_tag\"",
       "These components of \"e\"⌂ are not specified:",
       "  carrier :: \"int set\"",
       "  mult :: \"int \<Rightarrow> int \<Rightarrow> int\"",
       "  one :: \"int\"",
       "  inv :: \"int \<Rightarrow> int\""]);
  val _ = check (error_of "e: \"int group\" = \"undefined :: 'b monoid\"")
    "The assignment of the component \"others\"⌂ needs a type annotation on the term \"undefined\"";
  (*a component of the block's structure, written in full: its short name waits for zone D's
    reading (design doc C, section 18).  How the value prints is not the point here*)
  val _ =
    let
      val (text, _) =
        marks (complaint thy ("context group begin\n" ^
          "concept_instance x: monoid = \"monoid.carrier (group.monoid \<S>)\""))
      val text = first_line text;
    in
      if String.isPrefix ("The component \"others\"⌂ of \"group.x\" expects a concept type, " ^
          "but the assigned value \"") text andalso String.isSuffix "\" has type \"'a set\"" text
      then ()
      else error ("Unexpected text:\n" ^ text)
    end;

  (*the names of if clauses are distinct, and none is reserved*)
  val _ = check (error_of "e: group = zg if g: zg and g: \"True\"")
    "The name \"g\"⌂ is already used by another assumption⌂: \"zg\"";
  val _ = check (error_of "e: group = zg if ambient: zg")
    "The name \"ambient\" is reserved and cannot be used as the name of an assumption";

  (*a term whose head no declaration of an instance defines: the type error of Isabelle*)
  val _ =
    if String.isPrefix "Type unification failed"
      (error_of "e: group = x if g: x for x :: \"int group\"") then ()
    else error "Unexpected text";

  (*a condition that is no formula of HOL; a structure named like a for variable*)
  val _ = check (error_of ("e: monoid" ^ fields ^ " if c: \"PROP P\""))
    "The assumption \"c\"⌂ is not a formula of HOL: \"PROP P\"";
  val _ =
    if String.isPrefix "Duplicate fixed variable(s)"
      (error_of "e: \"'a monoid\" where others = K if K: \"'a monoid\" for K") then ()
    else error "Unexpected text";

  (*what a finished declaration in a concept prints, through the command, with (in group) and in
    the block: the name under that of the host*)
  fun in_concept text =
    let val (msg, printed) = capturing "Defined" (complaint thy) text in
      (case split_lines (cat_lines printed) of
        ["Defined the new constant", const, "Proved the concept fact", fact] => (const, fact)
      | lines => error ("Unexpected text:\n" ^ cat_lines lines ^ "\n" ^ msg))
    end;
  val (const, fact) =
    in_concept
      ("declare [[show_results]]\nconcept_instance (in group) samep: group = \"\<S>\" (transparent)\n" ^
       "  done");
  val _ = check const "  group.samep :: \"'a group \<Rightarrow> 'a group\"";
  val _ = \<^assert> (String.isPrefix "  group.samep: " fact);
  val (const, fact) =
    in_concept
      ("declare [[show_results]]\ncontext group begin\n" ^
       "concept_instance sameb: \"'a group\"\n" ^
       "  where monoid = \"\<S>\" (transparent)  inv = \"group.inv \<S>\" (transparent)\n" ^
       "  by (simp_all add: group.inv_closed group.l_inv group_axiom)\nend");
  val _ = check const "  group.sameb :: \"'a group \<Rightarrow> 'a group\"";
  val _ = \<^assert> (String.isPrefix "  group.sameb: " fact);

  (*an equation of rewrites that is redundant: the approved warning, one for each, at the
    equation; none is an error*)
  val (msg, warnings) =
    capturing "The rewriting" error_of
      ("zw: \"int group\" where monoid = zr  inv = \"uminus\"\n" ^
       "  rewrites \"dbl (group.monoid zw) x = dbl zr x\"\n" ^
       "    and \"monoid.one (group.monoid zw) = monoid.one zr\"");
  val _ = check msg "no error";
  val _ = check (cat_lines warnings)
    (cat_lines
      ["The rewriting \"dbl (group.monoid zw) x = dbl zr x\"⌂ is redundant and thus ignored",
       "The rewriting \"monoid.one (group.monoid zw) = monoid.one zr\"⌂ is redundant and thus ignored"]);
  (*each warning is at its equation: the second and the third line of the command*)
  val _ = \<^assert> (maps places_of warnings = ["2", "3"]);

  (*an attribute that no one has declared, on an equation of rewrites: refused at the declaration*)
  val _ =
    if String.isPrefix "Undefined attribute"
      (error_of "zw2: \"int group\" where monoid = zr  inv = \"uminus\"\n  rewrites [no_such_attribute]: \"dbl (group.monoid zw2) x = dbl zr x + 0\"")
    then ()
    else error "Unexpected text";

  (*two clauses that give one type argument two types, where it is not written: the type
    layer reports the field, as it does where the type is written*)
  val _ =
    check
      (error_of
        ("e: monoid where carrier = \"UNIV :: int set\"  " ^
          "mult = \"(+) :: nat \<Rightarrow> nat \<Rightarrow> nat\"  one = \"0\""))
      "The component \"mult\"⌂ of \"e\" expects type \"int \<Rightarrow> int \<Rightarrow> int\", but the assigned value \"(+)\" has type \"nat \<Rightarrow> nat \<Rightarrow> nat\"";

  (*a family by the name of an instance that is imported, and of two instances*)
  (*the marks: at the name of the family, and where each instance is defined*)
  val _ =
    \<^assert> (places_of (complaint thy "concept_family zint") =
      ["1"] @ defined_at thy \<^const_name>\<open>zint\<close>);
  val _ =
    \<^assert> (places_of (complaint thy
        ("concept_instance zint: monoid" ^ fields ^ "\n  by (auto simp: algebra_simps)\n" ^
          "concept_family zint")) =
      ["3"] @ defined_at thy \<^const_name>\<open>zint\<close> @ ["1"]);
  val _ = check (complaint thy "concept_family zint") (cat_lines
      ["Cannot declare the family \"zint\"⌂ because \"zint\"⌂ is already an instance of \"monoid\", defined in \"Core_Test\"",
       "Please use another name for the family"]);
  val _ =
    check
      (complaint thy
        ("concept_instance zint: monoid" ^ fields ^ "\n  by (auto simp: algebra_simps)\n" ^
          "concept_family zint"))
      (cat_lines
      ["Cannot declare the family \"zint\"⌂ because 2 instances are already named \"zint\":",
       "  \"zint\"⌂ defined in \"Core_Test\" as an instance of \"monoid\"",
       "  \"zint\"⌂ defined in \"Core_Test2\" as an instance of \"monoid\"",
       "Please use another name for the family"]);

  (*where the command cannot stand: the approved texts*)
  val _ = check (error_in "context semigroup begin" ("e: monoid" ^ fields))
    "concept_instance⌂ cannot be used inside the locale \"semigroup\"";
  val _ = check (error_in "context ord begin" ("e: monoid" ^ fields))
    "concept_instance⌂ cannot be used inside the class \"ord\"";
  val _ =
    check (error_in "context begin" ("e: monoid" ^ fields))
      "concept_instance⌂ cannot be used inside an unnamed context";
  val _ =
    check
      (error_in "context group begin context begin" ("e: monoid" ^ fields))
      "concept_instance⌂ cannot be used inside an unnamed context";
  val _ = check (error_in "instantiation tt :: ord begin" ("e: monoid" ^ fields))
    "concept_instance⌂ cannot be used in this context";
\<close>

end
