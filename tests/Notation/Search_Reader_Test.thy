theory Search_Reader_Test
  imports Concept.Concept Complex_Main
begin

text \<open>The reader of search term patterns, \<open>Concept_Notation.read_search_pattern\<close> (design D 5.11).
  Every failed check fails the build.  The results and messages are written to
  search_reader_test.out; where the design fixes no more than a part of one, only that part is
  checked.\<close>

declare [[coercion_enabled = false]]

ML \<open>
fun check name b = if b then () else error ("Search_Reader_Test: failed: " ^ name);
fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));

(*a text with positions, as at line 1 of no file*)
fun text s =
  Syntax.implode_input (Input.source true s (Position.put_id "0" Position.start, Position.none));
fun coercions b = Config.put Subtyping.coercion_enabled b;
fun search ctxt s = Concept_Notation.read_search_pattern ctxt (text s);
fun search1 ctxt s =
  (case search ctxt s of
    [r] => r
  | rs => error ("Search_Reader_Test: " ^ string_of_int (length rs) ^ " results for " ^ quote s));

(*the number of term checks made in the context that f is given, also where f fails*)
fun checks_of f ctxt =
  let
    val count = Synchronized.var "Search_Reader_Test.checks_of" 0;
    val counting =
      Context.proof_map (Syntax_Phases.Term_Check_Stages.add 1 (fn _ => fn run => fn () =>
        (Synchronized.change count (Integer.add 1); run ()))) ctxt;
    val _ = try f counting;
  in Synchronized.value count end;

(*for comparing terms: every type a dummy, every schematic variable at index 0*)
fun plain t =
  Term.map_types (K dummyT) t
  |> Term.map_aterms (fn Var ((x, _), _) => Var ((x, 0), dummyT) | u => u);
fun c name = Const (name, dummyT);
fun v x = Var ((x, 0), dummyT);

type result = term * (indexname * {candidates: term list, emptyset_index: bool}) list;
fun candidates_of ((_, places): result) = maps (#candidates o #2) places;
(*the head of a candidate below its abstractions*)
fun head t =
  (case head_of (Term.strip_abs_body t) of
    Const (name, _) => name
  | Free (x, _) => x
  | Var ((x, _), _) => "?" ^ x
  | _ => "");
val heads = sort_strings o map head;
fun has_const name = Term.exists_Const (fn (d, _) => d = name);

(*what a result reads as where each placeholder is the candidate that pick takes (10.1): the
  candidate applied to the placeholder's arguments in the term, beta-normal*)
fun reading ((t, places): result) pick =
  Term.map_aterms (fn u as Var (xi, _) =>
      (case AList.lookup (op =) places xi of
        SOME {candidates, ...} => pick candidates
      | NONE => u)
    | u => u) t
  |> Envir.beta_norm;
(*both the first and the last candidate of each placeholder read as expected*)
fun reads_as r expected =
  forall (fn pick => plain (reading r pick) aconv plain expected) [hd, List.last];

(*the results and messages, kept in a file to be read*)
val messages_file = \<^master_dir> + \<^path>\<open>search_reader_test.out\<close>;
val _ = File.write messages_file "";
fun keep label msg =
  File.append messages_file ("== " ^ label ^ "\n" ^ the_default "(none)" msg ^ "\n\n");
fun result_text ctxt (t, places) =
  let
    fun str t =
      XML.content_of (YXML.parse_body (Syntax.string_of_term ctxt t))
        handle ERROR _ => ML_Syntax.print_term t | TERM _ => ML_Syntax.print_term t;
    fun typ T =
      XML.content_of (YXML.parse_body (Syntax.string_of_typ ctxt T))
        handle ERROR _ => ML_Syntax.print_typ T | TYPE _ => ML_Syntax.print_typ T;
    fun place ((x, i), {candidates, emptyset_index}) =
      ("  ?" ^ x ^ string_of_int i ^ (if emptyset_index then ", emptyset_index" else "") ^ ":") ::
        map (fn g => "    " ^ str g ^ "  ::  " ^ typ (fastype_of g)) candidates;
  in cat_lines (str t :: maps place places) end;
fun record ctxt label rs = keep label (SOME (space_implode "\n--\n" (map (result_text ctxt) rs)));
fun record_count label n = keep label (SOME (string_of_int n));
\<close>


section \<open>The library\<close>

text \<open>\<open>monoid\<close>, \<open>group\<close> and \<open>sub\<close> as in Instance_Test, the multiplication written \<open>*\<close>; an
  entry of the table of an instance\<close>

datatype 'a ex = Lf 'a | Nd "'a ex" "'a ex"

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>*\<close> 70) + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
    and assoc: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> z \<in> carrier \<Longrightarrow> mult (mult x y) z = mult x (mult y z)"
    and unit [simp]: "one \<in> carrier" "x \<in> carrier \<Longrightarrow> mult one x = x" "x \<in> carrier \<Longrightarrow> mult x one = x"
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
  + assumes inv_closed: "x \<in> carrier \<Longrightarrow> inv x \<in> carrier"
    and l_inv: "x \<in> carrier \<Longrightarrow> mult (inv x) x = one"

concept_instance (in group) sub: group
  where carrier = "H"
    mult = "monoid.mult (group.monoid \<S>)"
    one = "monoid.one (group.monoid \<S>)"
    inv = "group.inv \<S>"
  if closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult (group.monoid \<S>) x y \<in> H"
    and one_in: "monoid.one (group.monoid \<S>) \<in> H"
    and inv_in: "\<And>x. x \<in> H \<Longrightarrow> group.inv \<S> x \<in> H"
    and subset: "H \<subseteq> monoid.carrier (group.monoid \<S>)"
  for H :: "'a set"
  by (simp_all add: closed one_in inv_in subsetD[OF subset]
    monoid.assoc[OF group.monoid[OF group_axiom]] group.monoid[OF group_axiom]
    group.l_inv[OF group_axiom])

context group.sub
begin
definition twice :: "'a \<Rightarrow> 'a" where "twice x = mult x x"
definition index :: "nat \<Rightarrow> 'a set" where "index i = H"
end

text \<open>in \<open>monoid\<close>'s block: a symbol on a constructor (fable_case_constructor_2026-12-29); a
  definition; an abbreviation with a symbol.  A refinement of \<open>monoid\<close> gives that symbol at a
  type of its own (as in Explicit_Test).\<close>

context monoid
begin
notation Nd (infixl \<open>\<oplus>\<close> 65)
definition pow :: "'a \<Rightarrow> nat \<Rightarrow> 'a" where "pow x n = (if n = 0 then one else mult x x)"
abbreviation cop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<odot>\<close> 70) where "cop x y \<equiv> mult y x"
end

concept 'a gact = "'a monoid" + assumes gact_triv: "True"
context gact
begin
definition act2 :: "'b \<Rightarrow> 'a \<Rightarrow> 'a" where "act2 c x = x"
notation act2 (infixl \<open>\<odot>\<close> 70)
end

text \<open>\<open>*\<close> at a type of another shape; \<open>0\<close>; a name that two concepts give, at one type that
  asks for a structure and one that does not\<close>

concept 'a action = carrier :: "'a set" + act :: "nat \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>*\<close> 70)
concept 'a addmonoid = carrier :: "'a set" + add :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>+\<close> 65) + nul :: 'a (\<open>0\<close>)
concept 'a nice1 = nice :: "'a monoid \<Rightarrow> bool"
concept 'a nice2 = nice :: "'a list \<Rightarrow> bool"

text \<open>an indexed constant that a concept displaces, as in the probe\<close>

record 'a mstruct = mmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
notation mmul (infixl \<open>\<circledast>\<index>\<close> 70)
concept 'a dotted = dot :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<circledast>\<close> 70)

text \<open>two candidates whose result is asked at a major parent: one of the child's type, one a type
  variable that the operands make the child's type\<close>

concept 'a gmk = gmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a group" (infixl \<open>\<boxtimes>\<close> 70)
concept 'a gop2 = gtwo :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<boxtimes>\<close> 70)
consts mon_pred :: "'a monoid \<Rightarrow> bool"

text \<open>a single candidate that drops an operand, as in Placeholder_Test\<close>

concept 'a base_op = elems :: "'a set"
concept 'a relation_op = compare_op :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<lhd>\<close> 50)
concept 'a first_op = "'a base_op" + r: "'a relation_op"
  where compare_op = "\<lambda>x y. x \<in> elems"

context group
begin
ML \<open>val group_ctxt = \<^context>;\<close>
end

context group.sub
begin
ML \<open>val sub_ctxt = \<^context>;\<close>
end

ML \<open>
val mult = \<^const_name>\<open>monoid.mult\<close>;
val act = \<^const_name>\<open>action.act\<close>;
val times = \<^const_name>\<open>times\<close>;
val group_monoid = \<^const_name>\<open>group.monoid\<close>;
(*group's entry of a key of monoid, on its view*)
fun on_view name t = plain t aconv c name $ (c group_monoid $ v "_S");
\<close>


section \<open>The candidates of the implicit form (5.11 items 1 and 2)\<close>

ML \<open>
val ctxt = \<^context>;

(*the same everywhere: no structure in scope is asked*)
fun same (((t1, places1), (t2, places2)): result * result) =
  plain t1 aconv plain t2 andalso
  eq_list (fn ((_, p1), (_, p2)) =>
      eq_list (op aconv) (map plain (#candidates p1), map plain (#candidates p2)))
    (places1, places2);
fun everywhere s =
  let val r = search1 ctxt s in
    record ctxt s [r];
    check (s ^ ": the same in a block") (same (r, search1 group_ctxt s));
    check (s ^ ": the same in an instance context") (same (r, search1 sub_ctxt s));
    r
  end;

val r = everywhere "?x * ?y = ?y * ?x";
val _ = check "*: a placeholder at each occurrence, with the same candidates in the same order"
  (case r of
    (_, [(_, {candidates = cs1, emptyset_index = false}), (_, {candidates = cs2, ...})]) =>
      eq_list (op aconv) (map plain cs1, map plain cs2)
  | _ => false);
val cs_star = candidates_of (search1 ctxt "?x * ?y");
val _ = check "*: what the type has of its own first" (head (hd cs_star) = times);
val _ = check "*: the concepts' entries, group's on its view and action's on its structure"
  (subset (op =) (heads cs_star, [times, mult, act]) andalso
    exists (on_view mult) cs_star andalso exists (fn t => plain t aconv c act $ v "_S") cs_star);
(*gact, a refinement of monoid's type, gives monoid's entry again*)
val _ = check "*: monoid's entry once, though its refinement gact gives it too"
  (length (filter (fn t => plain t aconv c mult $ v "_S") cs_star) = 1);
(*T15: the variables of an occurrence have names that no text can write*)
val _ = check "T15 *: every variable of the candidates of a name beginning with _"
  (case fold Term.add_var_names cs_star [] of
    [] => false
  | xis => forall (String.isPrefix "_" o #1) xis);

val r = everywhere "inv ?x";
val cs = candidates_of r;
val _ = check "inv: what the type has of its own first"
  (head (hd cs) = \<^const_abbrev>\<open>Hilbert_Choice.inv\<close>);
val _ = check "inv: and the concept's"
  (exists (fn t => plain t aconv c \<^const_name>\<open>group.inv\<close> $ v "_S") cs);

(*Isabelle reads carrier as a free variable, which is no candidate*)
val r = search1 ctxt "?x \<in> carrier";
val _ = record ctxt "?x \<in> carrier" [r];
val _ = check "a name that Isabelle reads as a free variable: the free variable is no candidate"
  (not (null (candidates_of r)) andalso
    subset (op =) (heads (candidates_of r),
      [\<^const_name>\<open>monoid.carrier\<close>, \<^const_name>\<open>action.carrier\<close>,
       \<^const_name>\<open>addmonoid.carrier\<close>]) andalso
    exists (on_view \<^const_name>\<open>monoid.carrier\<close>) (candidates_of r));
val _ = check "a name in no table: as Isabelle reads it, a free variable"
  (case search1 ctxt "foo ?x" of
    (Free ("foo", _) $ Var (("x", 0), _), []) => true
  | _ => false);
(*an instance's entry, its parameters schematic variables; the only candidate*)
val r = search1 ctxt "twice ?x";
val _ = record ctxt "twice ?x" [r];
val _ = check "a name of an instance's table: its entry"
  (case r of (t, []) => head t = \<^const_name>\<open>group.sub.twice\<close> | _ => false);
(*T16: the instance's parameters in the term, of names that no text can write*)
val _ = check "T16 twice ?x: the written ?x, the others of names beginning with _"
  (case List.partition (fn xi => xi = ("x", 0)) (Term.add_var_names (#1 r) []) of
    ([_], own as _ :: _) => forall (String.isPrefix "_" o #1) own
  | _ => false);

(*the owner concept does not block the refinement's symbol, at a type of its own*)
val r = search1 ctxt "?x \<odot> ?y";
val _ = record ctxt "?x \<odot> ?y" [r];
val _ = check "\<odot>: the owner's and the refinement's"
  (member (op =) (heads (candidates_of r)) \<^const_abbrev>\<open>monoid.cop\<close> andalso
    member (op =) (heads (candidates_of r)) \<^const_name>\<open>gact.act2\<close>);

(*a displaced indexed constant, on a variable of a type not known*)
val r = search1 ctxt "?x \<circledast> ?y";
val _ = record ctxt "?x \<circledast> ?y" [r];
val _ = check "\<circledast>: the concept's entry and the displaced indexed constant"
  (heads (candidates_of r) = sort_strings [\<^const_name>\<open>dotted.dot\<close>, \<^const_name>\<open>mmul\<close>]);

(*a mark in the pattern changes no implicit form*)
val s = "group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> ?x * ?y = ?z";
val r = search1 ctxt s;
val _ = record ctxt s [r];
val _ = check "a mark changes no implicit form"
  (eq_list (op aconv) (map plain (candidates_of r), map plain cs_star));
\<close>

ML \<open>
val ctxt = \<^context>;
(*a name in the structure term of a mark that only a later mark provides (5.5): the location's
  reader refuses it, the search reader gives it its candidates*)
val s = "sub\<^bsub>G\<^esub> (F carrier) \<lbrakk>structure\<rbrakk> \<Longrightarrow> group H \<lbrakk>structure\<rbrakk> \<Longrightarrow> ?P";
val m = message (fn () => Proof_Context.read_term_pattern ctxt (text s));
val _ = keep ("the location's reader: " ^ s) m;
val _ = check "the location's reader: cannot be resolved inside"
  (is_some m andalso String.isSubstring "cannot be resolved inside" (the m));
val rs = search ctxt s;
val _ = record ctxt s rs;
val _ = check "the search reader: carrier has its candidates there"
  (case rs of
    [r] => exists (fn t => head t = \<^const_name>\<open>monoid.carrier\<close>) (candidates_of r)
  | _ => false);
\<close>


section \<open>Placeholders and what they hand over (5.11 items 3 and 4, the contract)\<close>

ML \<open>
val ctxt = \<^context>;

val r = search1 ctxt "?x *\<^sub>\<emptyset> ?y";
val _ = check "k\<^sub>\<emptyset>: a placeholder with its one candidate, and its flag"
  (case r of
    (_, [(_, {candidates = [t], emptyset_index = true})]) => head t = times
  | _ => false);

(*a written structure of a type not known: a placeholder on it, whose candidates take it*)
val s = "?x *\<^bsub>?G\<^esub> ?y";
val r = search1 ctxt s;
val _ = record ctxt s [r];
val _ = check "a written structure of open type: a placeholder on it"
  (case r of
    (t, [(_, {emptyset_index = false, ...})]) =>
      (case strip_comb t of (Var _, [G, _, _]) => plain G aconv v "G" | _ => false)
  | _ => false);
val _ = check "a written structure of open type: the owners' entries on it"
  (subset (op =) (heads (candidates_of r), [mult, act]) andalso
    exists (fn t => plain (Envir.beta_norm (t $ v "G")) aconv c mult $ (c group_monoid $ v "G"))
      (candidates_of r));
val _ = check "a written structure of written type: read at once"
  (case search1 ctxt "?x *\<^bsub>(?G :: 'a group)\<^esub> ?y" of
    (t, []) => plain t aconv c mult $ (c group_monoid $ v "G") $ v "x" $ v "y"
  | _ => false);

(*an entry of an instance's table that needs parts of the written structure: the structure first,
  then the parts, then the operands; the candidate closed over the structure and the parts*)
val s = "twice\<^bsub>sub ?K\<^esub> ?x";
val r = search1 ctxt s;
val _ = record ctxt s [r];
val sub_term = c \<^const_name>\<open>group.sub\<close> $ v "_S" $ v "K";
val _ = check "an instance's entry on parts: the placeholder's arguments"
  (case r of
    (t, [_]) =>
      (case strip_comb t of
        (Var _, args) => eq_list (op aconv) (map plain args, [sub_term, v "_S", v "K", v "x"])
      | _ => false)
  | _ => false);
val _ = check "an instance's entry on parts: one candidate, as the contract reads it"
  (length (candidates_of r) = 1 andalso
    reads_as r (c \<^const_name>\<open>group.sub.twice\<close> $ v "_S" $ v "K" $ v "x"));

(*each application of the placeholder xi in t: the placeholder's type there and its arguments*)
fun occurrences xi t =
  let
    fun walk u =
      (case strip_comb u of
        (Var (xi', T), args) => (xi' = xi ? cons (T, args)) #> fold walk args
      | (Abs (_, _, b), args) => walk b #> fold walk args
      | (_, args) => fold walk args);
  in rev (walk t []) end;
(*the placeholder whose candidates have the constant name at their heads*)
fun placeholder_of name ((_, places): result) =
  #1 (the (find_first (fn (_, {candidates, ...}) => exists (fn g => head g = name) candidates)
    places));
(*at least two places, all of one type and with the same arguments*)
fun one_placeholder ((T, args) :: rest) =
      not (null rest) andalso
      forall (fn (U, args') => U = T andalso eq_list (op aconv) (args', args)) rest
  | one_placeholder [] = false;

(*a placeholder in a part of a written structure: in the part and in the structure, the same
  variable with the same arguments, one entry in the table; with the types written, the
  candidates read as the ordinary reading does*)
val s = "twice\<^bsub>group.sub ?G (?A *\<^bsub>?M\<^esub> ?B)\<^esub> ?x = ?y \<and> ?M = (?N :: 'b set monoid)";
val r = search1 ctxt s;
val _ = record ctxt s [r];
val _ = check "a placeholder in a part: at two places with the same arguments, once in the table"
  (length (#2 r) = 2 andalso one_placeholder (occurrences (placeholder_of mult r) (#1 r)));
val _ = check "a placeholder in a part: the ordinary reading"
  (reads_as r (Proof_Context.read_term_pattern ctxt (text s)));

(*a placeholder in a part that takes parts of its own: one type at both places*)
val s = "twice\<^bsub>sub (index\<^bsub>sub ?K\<^esub> ?i)\<^esub> ?x";
val r = search1 ctxt s;
val _ = record ctxt s [r];
val _ = check "a placeholder in a part with parts of its own: one type at both places"
  (one_placeholder (occurrences (placeholder_of \<^const_name>\<open>group.sub.index\<close> r) (#1 r)));
val _ = check "a placeholder in a part with parts of its own: as the contract reads it"
  (reads_as r
    (c \<^const_name>\<open>group.sub.twice\<close> $ v "_S" $
      (c \<^const_name>\<open>group.sub.index\<close> $ v "K" $ v "i") $ v "x"));

(*a single candidate that drops an operand stays a placeholder*)
val s = "?x \<lhd>\<^bsub>first_op (?G::nat base_op)\<^esub> ?y";
val r = search1 ctxt s;
val _ = record ctxt s [r];
val _ = check "a single candidate that drops an operand"
  (length (#2 r) = 1 andalso length (candidates_of r) = 1 andalso
    reads_as r (c \<^const_name>\<open>Set.member\<close> $ v "x" $ (c \<^const_name>\<open>base_op.elems\<close> $ v "G")));

(*the whole proposition: the structure as its concept fact (5.10)*)
val _ = check "the whole proposition sub ?K"
  (case search1 ctxt "sub ?K \<Longrightarrow> ?P" of
    (t, []) =>
      plain t aconv
        plain (Logic.mk_implies
          (HOLogic.mk_Trueprop (c \<^const_name>\<open>Search_Reader_Test.group\<close> $ sub_term),
           HOLogic.mk_Trueprop (v "P")))
  | _ => false);

(*T13: a placeholder's type keeps the base sort of the object logic where every part has it
  (item 4)*)
val _ = check "T13 the type variables of a placeholder's type: some, all of the base sort"
  (case search1 ctxt "?x * ?y" of
    (t, _) =>
      not (null (Term.add_tvars t [])) andalso
      forall (fn (_, S) => S = \<^sort>\<open>type\<close>) (Term.add_tvars t []));
\<close>


text \<open>A \<open>_\<close> inside a part of the written structure stands in the structure and in the part, as two
  variables.  The candidate of \<open>\<natural>\<close> uses both, so its reading has the two (5.11).\<close>

context group.sub
begin
notation "carrier \<inter> H" (\<open>\<natural>\<close>)
end

ML \<open>
val ctxt = \<^context>;
val s = "\<natural>\<^bsub>group.sub ?G (?f _)\<^esub>";
val r = search1 ctxt s;
val _ = record ctxt s [r];
val part = v "f" $ v "_dummy_";
val _ = check "a _ in a part: in the structure and in the part"
  (length (candidates_of r) = 1 andalso
    reads_as r
      (c \<^const_name>\<open>inf\<close> $
        (c \<^const_name>\<open>monoid.carrier\<close> $
          (c group_monoid $ (c \<^const_name>\<open>group.sub\<close> $ v "G" $ part))) $ part));
val _ = check "a _ in a part: two variables"
  (length (filter (fn (x, _) => x = "_dummy_") (Term.add_var_names (reading r hd) [])) = 2);
\<close>


section \<open>After the check (5.11 item 7)\<close>

ML \<open>
val ctxt = \<^context>;
val on = coercions true ctxt;

(*a type that narrows: the candidates whose types unify, at the unified type*)
val r = search1 ctxt "(?a::bool) * ?b";
val _ = record ctxt "(?a::bool) * ?b" [r];
val _ = check "a type that narrows"
  (heads (candidates_of r) = map (K mult) (candidates_of r) andalso
    exists (on_view mult) (candidates_of r) andalso
    forall (fn t => fastype_of t = \<^typ>\<open>bool \<Rightarrow> bool \<Rightarrow> bool\<close>) (candidates_of r));

(*2a: the place's type against times and the monoid's entries, which do not unify with it, and
  action's, which does; beside the same text where all of them unify.  A check by itself only
  with coercions, one for each type of candidate and place in the read.*)
val s = "(?n::nat) * (?x::real) = (?m::nat) * (?y::real)";
val s_fit = "(?n::nat) * (?k::nat) = (?m::nat) * (?l::nat)";
val _ = check "coercions off: only the candidate that unifies"
  (heads (candidates_of (search1 ctxt s)) = [act, act]);
val off_checks = checks_of (fn ctxt' => search ctxt' s) ctxt;
val _ = record_count "checks, coercions off: (?n::nat) * (?x::real) = (?m::nat) * (?y::real)" off_checks;
val _ = check "coercions off: no check by itself"
  (off_checks = checks_of (fn ctxt' => search ctxt' s_fit) ctxt);
val r = search1 on s;
val _ = record on (s ^ ", coercions on") [r];
val _ = check "coercions on: the others too, with the coercion on their operand"
  (subset (op =) ([times, mult, act], heads (candidates_of r)) andalso
    forall (fn t => has_const \<^const_name>\<open>of_nat\<close> t = (head t <> act)) (candidates_of r));
val on_checks = checks_of (fn ctxt' => search ctxt' s) on;
val _ = record_count "checks, coercions on: (?n::nat) * (?x::real) = (?m::nat) * (?y::real)" on_checks;
val _ = check "coercions on: one check by itself for each type of candidate, shared by the places"
  (on_checks = checks_of (fn ctxt' => search ctxt' s_fit) on + 2);

(*a structure as an operand takes a view, also with coercions off; the candidate of another type
  is not checked by itself*)
val s = "nice (?G::'a group)";
val r = search1 ctxt s;
val _ = record ctxt s [r];
val _ = check "a structure as an operand takes the view"
  (length (candidates_of r) = 1 andalso
    reads_as r (c \<^const_name>\<open>nice1.nice\<close> $ v "_S" $ (c group_monoid $ v "G")));
val _ = check "a structure as an operand: one check by itself"
  (checks_of (fn ctxt' => search ctxt' s) ctxt =
    checks_of (fn ctxt' => search ctxt' "nice (?M::'a monoid)") ctxt + 1);

(*the written structure takes no view: monoid's own pow, on the structure itself, is out; group's
  entry, on its view, stays*)
val s = "pow\<^bsub>?G\<^esub> ?x ?n = ?y \<and> ?G = (?H :: 'a group)";
val pow_read =
  c \<^const_name>\<open>HOL.conj\<close> $
    (c \<^const_name>\<open>HOL.eq\<close> $
      (c \<^const_name>\<open>monoid.pow\<close> $ (c group_monoid $ v "G") $ v "x" $ v "n") $ v "y") $
    (c \<^const_name>\<open>HOL.eq\<close> $ v "G" $ v "H");
val _ = List.app (fn (name, ctxt') =>
    let val r = search1 ctxt' s in
      record ctxt' (s ^ ", " ^ name) [r];
      check ("the written structure takes no view, " ^ name)
        (length (candidates_of r) = 1 andalso reads_as r pow_read)
    end)
  [("coercions off", ctxt), ("coercions on", on)];

(*a result asked at a major parent, the view put around it by the check by itself.  Coercions
  off: the gate lets only gmul be checked by itself, its result of a concept's type; gtwo, whose
  result only the operands make the child's type, is out.  Coercions on: both are checked*)
val s = "mon_pred ((?a::'c group) \<boxtimes> (?b::'c group))";
fun at_parent name =
  c \<^const_name>\<open>mon_pred\<close> $ (c group_monoid $ (c name $ v "_S" $ v "a" $ v "b"));
val r = search1 ctxt s;
val _ = record ctxt s [r];
val _ = check "a result at a major parent, coercions off: gmul only, the gate passing its result type"
  (length (candidates_of r) = 1 andalso reads_as r (at_parent \<^const_name>\<open>gmk.gmul\<close>));
val _ = check "a result at a major parent, coercions off: the gate lets one check by itself through"
  (checks_of (fn ctxt' => search ctxt' s) ctxt =
    checks_of (fn ctxt' => search ctxt' "(?a::'c group) \<boxtimes> (?b::'c group)") ctxt + 1);
val r = search1 on s;
val _ = record on (s ^ ", coercions on") [r];
val _ = check "a result at a major parent, coercions on: the check by itself keeps gtwo too"
  (length (candidates_of r) = 2 andalso
    eq_set (op aconv)
      (map (fn pick => plain (reading r pick)) [hd, List.last],
       map at_parent [\<^const_name>\<open>gmk.gmul\<close>, \<^const_name>\<open>gop2.gtwo\<close>]));

(*an abbreviation is kept as it is, also where it is checked by itself*)
val cop = \<^const_abbrev>\<open>monoid.cop\<close>;
val r = search1 ctxt "?x \<odot> ?y";
val _ = check "an abbreviation, unexpanded"
  (exists (fn t => head t = cop andalso not (has_const mult t)) (candidates_of r));
val s = "(?n::nat) \<odot> (?x::real)";
val _ = check "\<odot> coercions off: the refinement's alone"
  (heads (candidates_of (search1 ctxt s)) = [\<^const_name>\<open>gact.act2\<close>]);
val r = search1 on s;
val _ = record on (s ^ ", coercions on") [r];
val _ = check "an abbreviation checked by itself, unexpanded"
  (exists (fn t => head t = cop andalso has_const \<^const_name>\<open>of_nat\<close> t andalso
      not (has_const mult t)) (candidates_of r));
\<close>


section \<open>The pattern of a case clause (5.11 item 5)\<close>

ML \<open>
val ctxt = \<^context>;
val zero = \<^const_name>\<open>zero_class.zero\<close>;
(*HOL's check of the case (stage 1) sees the constructor: the case reads*)
val _ = check "0 in a case pattern: Isabelle's constructor"
  (case search ctxt "case ?n of 0 \<Rightarrow> ?a | Suc k \<Rightarrow> ?f k" of
    [(_, [])] => true
  | _ => false);
val _ = check "0\<^sub>\<emptyset> in a case pattern: read at once"
  (case search ctxt "case ?n of 0\<^sub>\<emptyset> \<Rightarrow> ?a | Suc k \<Rightarrow> ?f k" of
    [(_, [])] => true
  | _ => false);
val s = "case ?n of 0 \<Rightarrow> 0 | Suc k \<Rightarrow> ?f k";
val rs = search ctxt s;
val _ = record ctxt s rs;
val _ = check "0 in the right side of a clause: still open"
  (case rs of
    [(_, [(_, {candidates, ...})])] =>
      heads candidates = sort_strings [zero, \<^const_name>\<open>addmonoid.nul\<close>]
  | _ => false);

(*the two tests of fable_case_constructor_2026-12-29/DECISION.md: a constructor that only a
  block gives a symbol is no candidate in a case pattern, and is read elsewhere*)
val m = message (fn () => search ctxt "case ?t of a \<oplus> b \<Rightarrow> ?f a b | Lf x \<Rightarrow> ?g x");
val _ = keep "case ?t of a \<oplus> b \<Rightarrow> ?f a b | Lf x \<Rightarrow> ?g x" m;
val _ = check "a constructor that only a block gives, in a case pattern: zone D's error"
  (m = SOME (cat_lines
    ["Notation \"\<oplus>\" cannot be resolved: no implicit structure here provides it",
     "Please write \"\<oplus>\<^bsub>the structure\<^esub>\" to say which structure is meant"]));
val r = search1 ctxt "?a \<oplus> ?b";
val _ = record ctxt "?a \<oplus> ?b" [r];
val _ = check "the same constructor outside a case: read"
  (reads_as r (c \<^const_name>\<open>Nd\<close> $ v "a" $ v "b"));
\<close>


section \<open>Errors (5.11 item 7, 12.2)\<close>

ML \<open>
val ctxt = \<^context>;
fun error_of s = let val m = message (fn () => search ctxt s) in keep s m; m end;

(*the implicit form: the first line alone, with its position*)
val no_fit =
  "Notation \"*\" (line 1) cannot be resolved: no candidate fits its type \"bool \<Rightarrow> real \<Rightarrow> real\"";
val no_fit_inv =
  "The name \"inv\" (line 1) cannot be resolved: no candidate fits its type \"bool \<Rightarrow> real\"";
val _ = check "a symbol: the first line alone"
  (error_of "(?b::bool) * (?x::real)" = SOME no_fit);
val _ = check "a name: the first line alone, no line for a variable"
  (error_of "inv (?b::bool) = (?r::real)" = SOME no_fit_inv);
val _ = check "one paragraph for each, in the order of the text"
  (error_of "(?b::bool) * (?x::real) = ?z \<and> inv (?c::bool) = (?r::real)" =
    SOME (no_fit ^ "\n\n" ^ no_fit_inv));

(*a written structure: the texts of 12.2 as they are, with their candidates*)
val m = error_of "(?b::bool) *\<^bsub>?G\<^esub> (?x::real)";
val _ = check "a written structure of open type: the variant of 12.2"
  (is_some m andalso
    String.isSubstring
      "cannot be resolved: no candidate fits its type \"bool \<Rightarrow> real \<Rightarrow> real\"\nCandidates:\n"
      (the m) andalso
    List.last (split_lines (the m)) = "Please annotate \"?G\" with its type");
(*no candidate has a concept's type after the written structure: none is checked by itself, as
  where the operands fit*)
val _ = check "a written structure: no check by itself without a concept's type after it"
  (checks_of (fn ctxt' => search ctxt' "(?b::bool) *\<^bsub>?G\<^esub> (?x::real)") ctxt =
    checks_of (fn ctxt' => search ctxt' "(?b::bool) *\<^bsub>?G\<^esub> (?x::bool)") ctxt);
val m = error_of "?x *\<^bsub>?G\<^esub> ?y = ?z \<and> ?G = (?A :: 'a addmonoid)";
val _ = check "a written structure whose type the check gives: no concept with the type"
  (is_some m andalso String.isSubstring "no concept with the type" (the m) andalso
    String.isSubstring "of \"?G\" provides" (the m));
\<close>


section \<open>A part that a parse translation checks by itself (5.11 item 9)\<close>

text \<open>As \<open>mk_guard\<close> of AFP Simpl and \<open>string_tr\<close> of AFP Clean.  \<open>CHECKED\<close>: the checked part is
  the result (Clean).  \<open>GUARDED\<close>: the part as parsed beside its checked copy, every type with a
  schematic type variable erased (Simpl).  \<open>DROPPED\<close>: the part as parsed alone, the checked copy
  thrown away (Simpl where no guard results).\<close>

syntax
  "_checked_part" :: "logic \<Rightarrow> logic"  (\<open>CHECKED _\<close> [1000] 999)
  "_guarded_part" :: "logic \<Rightarrow> logic"  (\<open>GUARDED _\<close> [1000] 999)
  "_dropped_part" :: "logic \<Rightarrow> logic"  (\<open>DROPPED _\<close> [1000] 999)

parse_translation \<open>
  let
    fun checked ctxt t =
      Syntax.check_term ctxt (Exn.release (#2 (Syntax_Phases.decode_term ctxt ([], Exn.Res t))));
    (*Simpl's dummyfyT*)
    fun erase (T as TFree _) = T
      | erase (TVar _) = dummyT
      | erase (Type (c, Ts)) =
          let val Ts' = map erase Ts
          in if member (op =) Ts' dummyT then dummyT else Type (c, Ts') end;
    fun one f ctxt [t] = f ctxt t
      | one _ _ ts = raise TERM ("Search_Reader_Test: a checked part", ts);
  in
   [(\<^syntax_const>\<open>_checked_part\<close>, one checked),
    (\<^syntax_const>\<open>_guarded_part\<close>, one (fn ctxt => fn t =>
      Syntax.const \<^const_syntax>\<open>Pair\<close> $ t $ Term.map_types erase (checked ctxt t))),
    (\<^syntax_const>\<open>_dropped_part\<close>, one (fn ctxt => fn t => (checked ctxt t; t)))]
  end
\<close>

text \<open>an abbreviation that the check of a part expands\<close>

abbreviation (input) idt :: "'u \<Rightarrow> 'u" where "idt x \<equiv> x"

ML \<open>
val ctxt = \<^context>;
fun error_of s = let val m = message (fn () => search ctxt s) in keep s m; m end;
val pair_name = \<^const_name>\<open>Pair\<close>;
val twice_name = \<^const_name>\<open>group.sub.twice\<close>;
val star = map plain cs_star;
fun has_star_candidates ({candidates, ...}: {candidates: term list, emptyset_index: bool}) =
  eq_list (op aconv) (map plain candidates, star);
fun read_and_record s = let val r = search1 ctxt s in record ctxt s [r]; r end;

(*T1: the entry of the part's check is kept*)
val s = "CHECKED (?x * ?y)";
val r = read_and_record s;
val _ = check "T1 CHECKED: as the text itself" (same (r, search1 ctxt "?x * ?y"));
val _ = check "T1 CHECKED: the first candidate, as the ordinary reading"
  (plain (reading r hd) aconv plain (Proof_Context.read_term_pattern ctxt (text s)));

(*T2: the indices of two checks made during parsing are unique*)
val r = read_and_record "(CHECKED (?x * ?y), CHECKED (?z * ?w))";
val _ = check "T2 two CHECKED: two entries of two names, with *'s candidates, sharing no variable"
  (case r of
    (_, [(xi1, p1 as {candidates = cs1, ...}), (xi2, p2 as {candidates = cs2, ...})]) =>
      xi1 <> xi2 andalso has_star_candidates p1 andalso has_star_candidates p2 andalso
      null (inter (op =) (fold Term.add_var_names cs1 []) (fold Term.add_var_names cs2 []))
  | _ => false);

(*T3, T4: the type erased, inferred again by the main check, then filtered*)
val s = "GUARDED (?x * ?y)";
val r = read_and_record s;
val _ = check "T3 GUARDED: two placeholders, both in the table with *'s candidates"
  (case r of
    (Const (p, _) $ (Var (xi1, _) $ x1 $ y1) $ (Var (xi2, _) $ x2 $ y2), places) =>
      p = pair_name andalso xi1 <> xi2 andalso
      forall (fn u => plain u aconv v "x") [x1, x2] andalso
      forall (fn u => plain u aconv v "y") [y1, y2] andalso
      eq_set (op =) (map #1 places, [xi1, xi2]) andalso
      forall (has_star_candidates o #2) places
  | _ => false);
val _ = check "T3 GUARDED: the first candidates, as the ordinary reading"
  (plain (reading r hd) aconv plain (Proof_Context.read_term_pattern ctxt (text s)));
val r = read_and_record "GUARDED ((?a::bool) * ?b)";
val _ = check "T4 GUARDED, a type that narrows: two entries, each narrowed"
  (length (#2 r) = 2 andalso
    forall (fn (_, {candidates, ...}) =>
        forall (fn t => head t = mult andalso fastype_of t = \<^typ>\<open>bool \<Rightarrow> bool \<Rightarrow> bool\<close>)
          candidates andalso
        exists (on_view mult) candidates)
      (#2 r));

(*T5: the main check goes on from the index of a check whose result was thrown away*)
val _ = check "T5 DROPPED: as the text itself"
  (same (read_and_record "DROPPED (?x * ?y)", search1 ctxt "?x * ?y"));

(*T6, T7: parts of a written structure in a checked part*)
val s = "twice\<^bsub>sub ?K\<^esub> ?x";
val r = read_and_record ("CHECKED (" ^ s ^ ")");
val twice_read = c twice_name $ v "_S" $ v "K" $ v "x";
val _ = check "T6 CHECKED, an instance's entry on parts: as the text itself"
  (same (r, search1 ctxt s) andalso reads_as r twice_read);
val s' = "twice\<^bsub>group.sub ?G (idt ?K)\<^esub> ?x";
val r' = read_and_record ("CHECKED (" ^ s' ^ ")");
val _ = check "T6 CHECKED, an abbreviation in a part: as the text itself, the candidate closed"
  (same (r', search1 ctxt s') andalso
    reads_as r' (c twice_name $ v "G" $ v "K" $ v "x") andalso
    forall (fn t => null (Term.add_frees t [])) (candidates_of r'));
val r = read_and_record ("GUARDED (" ^ s ^ ")");
val _ = check "T7 GUARDED, an instance's entry on parts: two entries, as the contract reads them"
  (length (#2 r) = 2 andalso reads_as r (c pair_name $ twice_read $ twice_read));

(*T8: a check whose input holds an earlier check's placeholder*)
val _ = check "T8 CHECKED inside CHECKED: as the text itself"
  (same (read_and_record "CHECKED (inv (CHECKED (?x * ?y)))", search1 ctxt "inv (?x * ?y)"));

(*T9, T10: the paragraph and its position; one paragraph for the placeholders of the part as
  parsed and of its checked copy (12.1)*)
val _ = check "T9 CHECKED, no candidate fits: the paragraph with its position"
  (error_of "CHECKED ((?b::bool) * (?x::real))" = SOME no_fit);
val _ = check "T10 GUARDED, no candidate fits: the paragraph once"
  (error_of "GUARDED ((?b::bool) * (?x::real))" = SOME no_fit);

(*T11: a batch without a trigger has the table in its context: Isabelle's own type error prints
  the part's placeholder as written (5.8)*)
val m = error_of "CHECKED ((?x::nat) * (?y::nat)) \<and> True";
val _ = check "T11 Isabelle's type error: the part's placeholder as written"
  (is_some m andalso String.isSubstring "?x * ?y" (the m) andalso
    not (String.isSubstring "placeholder" (the m)));

(*a check made during parsing in each of two parts: their instance's parameters share no
  variable*)
val _ = check "two CHECKED parts with an instance's entry: the parameters share no variable"
  (case read_and_record "(CHECKED (twice ?x), CHECKED (twice ?y))" of
    (Const (p, _) $ a $ b, _) =>
      p = pair_name andalso head a = twice_name andalso head b = twice_name andalso
      null (inter (op =) (Term.add_var_names a []) (Term.add_var_names b []))
  | _ => false);

(*a check nested in a later stage of the reader's own check goes on from the read's variable: a
  stage after type inference, on a local context only, puts (?a::nat) * (?b::nat), checked in its
  own context, for nested_part; the types written, so that it fits the place of nested_part*)
val nested_ctxt =
  Context.proof_map
    (Syntax_Phases.term_check 0 "Search_Reader_Test.nested" (fn ctxt' =>
      map (Term.map_aterms
        (fn Free ("nested_part", _) => Syntax.read_term ctxt' "(?a::nat) * (?b::nat)" | u => u))))
    ctxt;
val s = "(?x * ?y, nested_part :: nat)";
val r = search1 nested_ctxt s;
val _ = record nested_ctxt s [r];
val _ = check "a check nested in a later stage: both placeholders in the table, sharing no variable"
  (case r of
    (_, [(_, p1), (_, p2)]) =>
      not (null (#candidates p1)) andalso not (null (#candidates p2)) andalso
      null (inter (op =) (fold Term.add_var_names (#candidates p1) [])
        (fold Term.add_var_names (#candidates p2) []))
  | _ => false);

(*T17: the user's ?S outside a part, at the index of a structure variable that the part's check
  makes: it stays the user's*)
val _ =
  (case get_first (fn ("_S", i) => SOME i | _ => NONE)
      (fold Term.add_var_names (candidates_of (read_and_record "(CHECKED (?x * ?y), ?z)")) []) of
    NONE => check "T17 a structure variable among the candidates" false
  | SOME i =>
      let val r = read_and_record ("(CHECKED (?x * ?y), ?S." ^ string_of_int i ^ ")") in
        check "T17 the user's ?S at the index of a structure variable: in the term, in no candidate"
          (member (op =) (Term.add_var_names (#1 r) []) ("S", i) andalso
            member (op =) (fold Term.add_var_names (candidates_of r) []) ("_S", i) andalso
            not (member (op =) (fold Term.add_var_names (candidates_of r) []) ("S", i)))
      end);

(*T18: the user's variable outside a part, at the name, without _, and index of an instance's
  parameter that the part's check puts in the term: both stand in the term*)
val _ =
  (case filter (String.isPrefix "_" o #1)
      (Term.add_var_names (#1 (read_and_record "(CHECKED (twice ?x), ?z)")) []) of
    [] => check "T18 an instance's parameter in the term" false
  | (x, i) :: _ =>
      let
        val user = (unprefix "_" x, i);
        val r =
          read_and_record ("(CHECKED (twice ?x), ?" ^ #1 user ^ "." ^ string_of_int i ^ ")");
        val xis = Term.add_var_names (#1 r) [];
      in
        check "T18 the user's variable at an instance parameter's name and index: both in the term"
          (member (op =) xis user andalso member (op =) xis (x, i))
      end);

(*T14: the tool's limit in pattern mode: a checked part's type variables are fixed in the main
  check, so a place that asks for a particular type refuses it in both readings*)
val s = "CHECKED (?x * ?y) = (1::nat)";
val m = error_of s;
val m_plain = message (fn () => Proof_Context.read_term_pattern ctxt (text s));
val _ = keep ("the location's reader: " ^ s) m_plain;
fun isabelle_type_error m =
  (case m of
    SOME msg =>
      String.isPrefix "Type unification failed" msg andalso
      String.isSubstring "Operand:   1 :: nat" msg
  | NONE => false);
val _ = check "T14 a checked part at a place of a particular type: Isabelle's type error in both"
  (isabelle_type_error m andalso isabelle_type_error m_plain);
\<close>


section \<open>The ordinary reading\<close>

ML \<open>
val _ = check "outside every block * reads as times, as before"
  (case Proof_Context.read_term_pattern \<^context> "?x * ?y" of
    Const (d, _) $ Var (("x", 0), _) $ Var (("y", 0), _) => d = \<^const_name>\<open>times\<close>
  | _ => false);
\<close>


section \<open>Several parse trees (5.11 item 8)\<close>

text \<open>One syntax of two constants gives two parse trees where the option \<open>overloaded_syntax\<close> is
  off: to the end of this theory.\<close>

declare [[overloaded_syntax = false]]

consts
  quote_nat :: "nat \<Rightarrow> nat"  (\<open>\<lblot>_\<rblot>\<close>)
  quote_bool :: "bool \<Rightarrow> bool"  (\<open>\<lblot>_\<rblot>\<close>)

ML \<open>
val ctxt = \<^context>;
fun error_of s = let val m = message (fn () => search ctxt s) in keep s m; m end;
val quote_nat = \<^const_name>\<open>quote_nat\<close> and quote_bool = \<^const_name>\<open>quote_bool\<close>;
fun term_heads rs = map (fn (t, _) => head t) rs;

val rs = search ctxt "\<lblot>?n\<rblot>";
val _ = record ctxt "\<lblot>?n\<rblot>" rs;
val _ = check "two trees that check: two results"
  (length rs = 2 andalso eq_set (op =) (term_heads rs, [quote_nat, quote_bool]));
val _ = check "two trees: the same list in each read"
  (eq_list same (rs, search ctxt "\<lblot>?n\<rblot>"));
val _ = check "one tree that checks: one result"
  (term_heads (search ctxt "\<lblot>(?n::nat)\<rblot>") = [quote_nat]);
(*the tree of bool passes Pure's check, but leaves * no candidate*)
val s = "\<lblot>?n\<rblot> * (?x::nat)";
val rs = search ctxt s;
val _ = record ctxt s rs;
val _ = check "two trees that check, one keeps a candidate at each placeholder: its result alone"
  (case rs of
    [(t, _)] => has_const quote_nat t andalso not (has_const quote_bool t)
  | _ => false);
val s = "\<lblot>(?n::int)\<rblot>";
val m = message (fn () => search ctxt s);
val _ = keep ("no tree checks: " ^ s) m;
val _ = keep "the location's reader on it"
  (message (fn () => Proof_Context.read_term_pattern ctxt (text s)));
val _ = check "no tree checks: an error" (is_some m);
(*where no tree checks, the only checks are Pure's own of the trees*)
val _ = check "no tree checks: no check but Pure's"
  (checks_of (fn ctxt' => search ctxt' s) ctxt =
    checks_of (fn ctxt' => Proof_Context.read_term_pattern ctxt' (text s)) ctxt);

(*errors (5.11 item 7, 12.2)*)
val m = error_of "(\<lblot>?n\<rblot>, (?b::bool) * (?x::real))";
val _ = check "two trees that check, neither keeps a candidate: the paragraph once"
  (m = SOME no_fit);
(*the tree of nat leaves only the second * without a candidate, the tree of bool both*)
val no_fit_int =
  "Notation \"*\" (line 1) cannot be resolved: no candidate fits its type \"bool \<Rightarrow> int \<Rightarrow> int\"";
val m = error_of "(\<lblot>?n\<rblot> * (?x::real), (?b::bool) * (?y::int))";
val _ = check
  "two trees that check, neither keeps a candidate: each paragraph once, in the order of the text"
  (m = SOME (no_fit ^ "\n\n" ^ no_fit_int));

(*T12: Pure's checks of the parse trees write placeholders and disturb nothing*)
val s = "(\<lblot>?n\<rblot> * (?z::nat), CHECKED (?x * ?y))";
val rs = search ctxt s;
val _ = record ctxt s rs;
val _ = check "T12 two trees and a CHECKED part: the result of the tree of nat, two entries"
  (case rs of
    [(t, places)] =>
      has_const quote_nat t andalso not (has_const quote_bool t) andalso length places = 2
  | _ => false);
val rs' = search ctxt s;
val _ = check "T12 a second read: the same list" (eq_list same (rs, rs'));
val _ = check "T12 a second read: numbered alike" (rs = rs');
\<close>

end
