theory Selector_Subgoaler_Request_Test
  imports Instance_Test
begin

text \<open>A request in force does not act on a condition concept t that the subgoaler of the
  selector Simpset hands to the solvers as written (selector_simpset_init): the search reads it
  by the flags.  ii.monoid, of Instance_Test, has no transparent clause; its carrier is UNIV.  The
  condition of e is closed by a fact on it as written, concept (yy (monoid.carrier ii.monoid)),
  with the request as without it, and not by a fact on the value the request reads,
  concept (yy UNIV); the condition of n, which is no concept fact, is still read under the
  request.  Every line is checked; the lines that differ fail the theory together.\<close>

axiomatization yy :: "int set \<Rightarrow> int monoid" and ll rr hh bb :: "int monoid \<Rightarrow> int monoid"
    and Q :: "int set \<Rightarrow> bool"
  where e: "concept (yy (monoid.carrier s)) \<Longrightarrow> ll s = rr s"
    and n: "Q (monoid.carrier s) \<Longrightarrow> hh s = bb s"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (fold Simplifier.add_simp @{thms e n}))\<close>

ML \<open>
  fun assumed s ctxt =
    Assumption.add_assumes [Thm.cterm_of ctxt (Syntax.read_prop ctxt s)] ctxt |>> the_single;
  fun handed s ctxt =
    let val (th, ctxt') = assumed s ctxt in Concept_Reasoner.extract_concepts [th] ctxt' end;
  val req = U.request [\<^const_name>\<open>ii.monoid\<close>];
  val c1 = handed "concept (yy (UNIV :: int set))" \<^context>;
  val c2 = handed "concept (yy (monoid.carrier ii.monoid))" \<^context>;
  val (q, c3) = assumed "Q (UNIV :: int set)" \<^context>;
  val c3 = Simplifier.add_prems [q] c3;
  val checks =
   [("a fact on the value, the request", req c1, "ll ii.monoid", "ll ii.monoid"),
    ("a fact on the value, no request", c1, "ll ii.monoid", "ll ii.monoid"),
    ("a fact as the condition is written, the request", req c2, "ll ii.monoid", "rr ii.monoid"),
    ("a fact as the condition is written, no request", c2, "ll ii.monoid", "rr ii.monoid"),
    ("no concept condition, the request", req c3, "hh ii.monoid", "bb ii.monoid")];
  val bad = checks |> map_filter (fn (name, ctxt, s, expected) =>
    let val t = U.rewritten ctxt s in
      if t aconv Syntax.read_term ctxt expected then NONE
      else SOME (name ^ ": " ^ s ^ " gives " ^ Syntax.string_of_term ctxt t)
    end);
  val _ = if null bad then () else error (cat_lines bad);
\<close>

end
