(*How the package names the variables that it fixes: no name is a variant among the names that
  the context has taken, so two contexts that differ in these names, and in how far their
  counters stand, order the fixed terms alike (4.14 of the plan of the cache)*)
theory Names_Test
  imports Concept.Concept
begin

ML \<open>
val natT = \<^typ>\<open>nat\<close>;
val T = TVar (("'x", 0), \<^sort>\<open>type\<close>);

(*a context made from ctxt in which a type and a term variable have been fixed before*)
fun advanced ctxt =
  #context (Concept_Type.fix_schematics ctxt [Var (("u", 0), TVar (("'u", 0), \<^sort>\<open>type\<close>))]);

fun fixed ctxt ts t = #fix (Concept_Type.fix_schematics ctxt ts) t;
\<close>

text \<open>A term variable: \<open>?b\<close> against the free variable \<open>ba\<close> and against constants.\<close>

ML \<open>
val _ =
  let
    val b = Var (("b", 0), natT) and ba = Free ("ba", natT);
    val b1 = fixed \<^context> [b, ba] b;
    val b2 = fixed (advanced (Variable.declare_term (Free ("b", natT)) \<^context>)) [b, ba] b;
    fun same u = Term_Ord.term_ord (b1, u) = Term_Ord.term_ord (b2, u);
  in
    \<^assert> (b1 <> b2);
    \<^assert> (same ba);
    \<^assert> (same \<^term>\<open>0 :: nat\<close>);
    \<^assert> (same \<^term>\<open>Suc\<close>)
  end;
\<close>

text \<open>A type variable: \<open>xs :: ?'x list\<close> against \<open>ys :: 'b list\<close>.\<close>

ML \<open>
val _ =
  let
    val xs = Var (("xs", 0), HOLogic.listT T) and ys = Free ("ys", \<^typ>\<open>'b list\<close>);
    val declared =
      \<^context> |> Variable.declare_typ \<^typ>\<open>'a\<close> |> Variable.declare_typ \<^typ>\<open>'c\<close>;
    val U1 = fastype_of (fixed \<^context> [xs, ys] xs);
    val U2 = fastype_of (fixed (advanced declared) [xs, ys] xs);
    fun same U = Term_Ord.typ_ord (U1, U) = Term_Ord.typ_ord (U2, U);
  in
    \<^assert> (U1 <> U2);
    \<^assert> (same (fastype_of ys));
    \<^assert> (same \<^typ>\<open>nat list\<close>)
  end;
\<close>

text \<open>Two type variables of one term are numbered in the order of the term.\<close>

ML \<open>
val _ =
  let
    val U = TVar (("'y", 0), \<^sort>\<open>type\<close>);
    val p = Var (("p", 0), HOLogic.mk_prodT (T, U));
    fun parts ctxt = HOLogic.dest_prodT (fastype_of (fixed ctxt [p] p));
    val (A1, B1) = parts \<^context> and (A2, B2) = parts (advanced \<^context>);
  in
    \<^assert> (A1 <> A2);
    \<^assert> (Term_Ord.typ_ord (A1, B1) = LESS andalso Term_Ord.typ_ord (A2, B2) = LESS)
  end;
\<close>

text \<open>The focus on premises: the premise \<open>P ?v\<close> with \<open>?v :: ?'x\<close>, in two contexts that
  differ in the names taken; the state comes back as it was.\<close>

ML \<open>
val _ =
  let
    val goal = Logic.mk_implies (Free ("P", T --> propT) $ Var (("v", 0), T), Free ("Q", propT));
    fun focused ctxt =
      let
        val st = Goal.init (Thm.cterm_of ctxt goal);
        val seen = Unsynchronized.ref [];
        val [st'] =
          Seq.list_of
            (Concept_Type.FOCUS_PREMS (fn {prems, ...} =>
              (seen := map Thm.prop_of prems; all_tac)) ctxt 1 st);
        val _ = \<^assert> (Thm.prop_of st' aconv Thm.prop_of st);
      in ! seen end;
    val declared = Variable.declare_term (Free ("v", \<^typ>\<open>'a\<close>)) \<^context>;
    val prems1 = focused \<^context> and prems2 = focused declared;
  in
    \<^assert> (length prems1 = 1);
    \<^assert> (not (exists (Term.exists_subterm is_Var) prems1));
    \<^assert> (not (exists (Term.exists_type (Term.exists_subtype is_TVar)) prems1));
    \<^assert> (eq_list (op aconv) (prems1, prems2))
  end;
\<close>

text \<open>The focus on premises: a variable that the tactic leaves is apart from the variable of
  the premise, which has its name.\<close>

ML \<open>
val _ =
  let
    val x = Var (("x", 0), natT);
    val goal =
      Logic.mk_implies
        (HOLogic.mk_Trueprop (Free ("S", natT --> HOLogic.boolT) $ x),
          HOLogic.mk_Trueprop (HOLogic.exists_const natT $ Free ("R", natT --> HOLogic.boolT)));
    val [st'] =
      Seq.list_of
        (Concept_Type.FOCUS_PREMS (fn {context, ...} => resolve_tac context @{thms exI} 1)
          \<^context> 1 (Goal.init (Thm.cterm_of \<^context> goal)));
    val vars = Term.add_vars (Thm.prem_of st' 1) [];
  in
    \<^assert> (member (op =) vars (dest_Var x));
    \<^assert> (length vars = 2)
  end;
\<close>

text \<open>The attribute on a proposition with a parameter and a schematic type variable: the
  theorem has the binder as it is written and the type variable schematic, also where the
  context has taken the name of the binder.\<close>

concept 'a nm = carrier :: "'a set"

ML \<open>
val _ =
  let
    fun proved ctxt =
      Thm.prop_of
        (Concept_Fact.prove_proposition ctxt
          ("\<And>H :: ?'c nm. nm H \<Longrightarrow> nm H", Position.none));
    fun check prop =
     (\<^assert> (map #1 (Term.strip_all_vars prop) = ["H"]);
      \<^assert> (null (Term.add_tfrees prop []));
      \<^assert> (map (#1 o #1) (Term.add_tvars prop []) = ["'c"]));
  in
    check (proved \<^context>);
    check (proved (Variable.declare_term (Free ("H", natT)) \<^context>))
  end;
\<close>

end
