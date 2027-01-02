theory Table_Test
  imports Concept.Concept
begin

text \<open>The static notation table of a concept, the structure of the block as the only source,
  and the reading of a trigger that has one candidate (notation plan 6.2, 6.3.1 to 6.3.4, 6.3.7
  level 5, 6.3.8, 6.4 first step).  Until the command hands the mixfix of a component over, the
  tests give components their symbols from ML.\<close>

ML \<open>
fun check name b = if b then () else error ("Table_Test: failed: " ^ name);

(*a symbol for the component or definition of this name*)
fun symbol concept name mx thy =
  let
    val {term, ...} =
      the (find_first (fn e: Concept_Notation.own => #key e = name)
        (Concept_Notation.own_entries thy concept));
  in
    Concept_Notation.declare_notation {concept = concept, name = name, term = term, mixfix = mx} thy
  end;

fun infixl_ s p = Infixl (Input.string s, p, Position.no_range);
fun infix_ s p = Infix (Input.string s, p, Position.no_range);

fun reads ctxt s expected = Syntax.read_term ctxt s aconv Syntax.read_term ctxt expected;

fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));

(*a term as the context prints it*)
fun printed ctxt s =
  Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term ctxt) (Syntax.read_term ctxt s));

(*the messages, kept in a file to be read*)
val messages_file = \<^master_dir> + \<^path>\<open>table_test.out\<close>;
val _ = File.write messages_file "";
fun keep label msg = File.append messages_file ("== " ^ label ^ "\n" ^ the_default "(none)" msg ^ "\n\n");

(*the refusal of a symbol that no implicit structure provides, read without a position*)
fun no_structure symbol =
  "Notation " ^ quote symbol ^ " cannot be resolved: no implicit structure here provides it\n" ^
  "Please write " ^ quote (symbol ^ "\<^bsub>the structure\<^esub>") ^ " to say which structure is meant";

(*the message of a command that is refused, the line of its position left out*)
fun refusal thy text =
  (case Exn.result (fn () =>
      fold Toplevel.command_exception (Outer_Syntax.parse_text thy (K {skip_theory = false, theory = thy}) Position.none text)
        (Toplevel.make_state (SOME (Context.Theory thy)))) () of
    Exn.Res _ => NONE
  | Exn.Exn exn =>
      SOME (Protocol_Message.clean_output (Runtime.exn_message exn)
        |> split_lines |> filter_out (String.isPrefix "At command") |> filter_out (fn l => l = "") |> cat_lines));

(*the keys of the table of a concept*)
fun keys thy concept = sort_distinct string_ord (map #key (Concept_Notation.table thy concept));
fun entry_terms thy concept key =
  Concept_Notation.table thy concept |> filter (fn e => #key e = key) |> map #term;
\<close>


section \<open>A concept with components\<close>

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
    and assoc: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> z \<in> carrier \<Longrightarrow> mult (mult x y) z = mult x (mult y z)"
    and unit: "one \<in> carrier" "x \<in> carrier \<Longrightarrow> mult one x = x" "x \<in> carrier \<Longrightarrow> mult x one = x"

setup \<open>
  symbol \<^const_name>\<open>monoid\<close> "mult" (infixl_ "\<otimes>" 70)
  #> symbol \<^const_name>\<open>monoid\<close> "one" (Mixfix.mixfix "\<one>")
\<close>

ML \<open>
val thy = \<^theory>;
val monoid = \<^const_name>\<open>monoid\<close>;
val _ = check "the names of the components are keys"
  (forall (Concept_Notation.is_name_key thy) ["carrier", "mult", "one"]);
val _ = check "the keys of monoid"
  (keys thy monoid = ["_const_one", "_infix_otimes", "carrier", "mult", "one"]);
val _ = check "the entry of a component is its selector on the structure"
  (case entry_terms thy monoid "carrier" of
    [Const (\<^const_name>\<open>monoid.carrier\<close>, _) $ Free ("\<S>", _)] => true | _ => false);
\<close>

context monoid
begin

ML \<open>
val ctxt = \<^context>;
val _ = check "a name in the block" (reads ctxt "carrier" "monoid.carrier \<S>");
val _ = check "a symbol in the block" (reads ctxt "x \<otimes> y" "monoid.mult \<S> x y");
val _ = check "a symbol without arguments" (reads ctxt "\<one>" "monoid.one \<S>");
val _ = check "nested" (reads ctxt "x \<otimes> \<one> \<otimes> y \<in> carrier"
  "monoid.mult \<S> (monoid.mult \<S> x (monoid.one \<S>)) y \<in> monoid.carrier \<S>");
val _ = check "the section" (reads ctxt "(\<otimes>)" "monoid.mult \<S>");
val _ = check "the section applied" (reads ctxt "foldr (\<otimes>) xs \<one>"
  "foldr (monoid.mult \<S>) xs (monoid.one \<S>)");
val _ = check "under a binder" (reads ctxt "\<forall>x\<in>carrier. x \<otimes> \<one> = x"
  "\<forall>x\<in>monoid.carrier \<S>. monoid.mult \<S> x (monoid.one \<S>) = x");
(*the operands get their types from the structure*)
val _ = check "the type of an operand"
  (case Syntax.read_term ctxt "x \<otimes> y" of
    _ $ Free ("x", T) $ _ => T = \<^typ>\<open>'a\<close> | _ => false);
(*a fixed variable stays a variable*)
val (_, ctxt') = Variable.add_fixes ["carrier"] ctxt;
val _ = check "a fixed variable of the name"
  (case Syntax.read_term ctxt' "carrier" of Free ("carrier", _) => true | _ => false);
(*the check returns its own output as it is*)
val t = Syntax.read_term ctxt "x \<otimes> y";
val _ = check "idempotent" (Syntax.check_term ctxt t aconv t);
\<close>

text \<open>A definition in the block: its short name is a name of the concept; its mixfix annotation
  gives it a symbol.\<close>

definition sq where "sq x = x \<otimes> x"

definition twice (\<open>_\<dagger>\<close> [1000] 999) where "twice x = sq x"

ML \<open>
val ctxt = \<^context>;
val _ = check "the definition is read with the symbol"
  (Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>monoid.mult\<close>) (Thm.prop_of @{thm sq_def}));
val _ = check "the name of a definition" (reads ctxt "sq x" "monoid.sq \<S> x");
val _ = check "the symbol of a definition" (reads ctxt "x\<dagger>" "monoid.twice \<S> x");
\<close>

end

ML \<open>
val thy = \<^theory>;
val _ = check "the keys of monoid after its block"
  (keys thy monoid =
    ["_const_one", "_infix_otimes", "_postfix_dagger", "carrier", "mult", "one", "sq", "twice"]);
\<close>


section \<open>A concept with a major parent\<close>

concept 'a group = "'a monoid" + gi :: "'a \<Rightarrow> 'a"
  + assumes gi_closed: "x \<in> carrier \<Longrightarrow> gi x \<in> carrier"
    and l_inv: "x \<in> carrier \<Longrightarrow> mult (gi x) x = one"

ML \<open>
val thy = \<^theory>;
val group = \<^const_name>\<open>group\<close>;
val _ = check "group has the keys of monoid and its own"
  (subset (op =) (keys thy monoid, keys thy group) andalso member (op =) (keys thy group) "gi");
val _ = check "an entry of the major parent is under its view"
  (case entry_terms thy group "carrier" of
    [Const (\<^const_name>\<open>monoid.carrier\<close>, _) $
      (Const (\<^const_name>\<open>group.monoid\<close>, _) $ Free ("\<S>", T))] =>
        T = \<^typ>\<open>'a group\<close>
  | _ => false);
\<close>

context group
begin

ML \<open>
val ctxt = \<^context>;
val _ = check "an inherited name" (reads ctxt "carrier" "monoid.carrier (group.monoid \<S>)");
val _ = check "an inherited symbol" (reads ctxt "x \<otimes> y" "monoid.mult (group.monoid \<S>) x y");
val _ = check "an own name" (reads ctxt "gi x" "group.gi \<S> x");
val _ = check "an inherited definition" (reads ctxt "sq x" "monoid.sq (group.monoid \<S>) x");
val _ = check "together" (reads ctxt "gi x \<otimes> x = \<one>"
  "monoid.mult (group.monoid \<S>) (group.gi \<S> x) x = monoid.one (group.monoid \<S>)");
\<close>

end


section \<open>A view with a qualifier\<close>

concept 'a order = le :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes refl: "le x x"

setup \<open>symbol \<^const_name>\<open>order\<close> "le" (infix_ "\<sqsubseteq>" 50)\<close>

concept 'a ordered_group = "'a group" + ord: "'a order"
  + assumes mono: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> z \<in> carrier \<Longrightarrow> mult x z = mult y z \<Longrightarrow> x = y"

ML \<open>
val thy = \<^theory>;
val ordered_group = \<^const_name>\<open>ordered_group\<close>;
(*the qualifier is a name of its own; the view brings its symbols, not its names*)
val _ = check "the qualifier is a key" (member (op =) (keys thy ordered_group) "ord");
val _ = check "the symbol of the view is a key"
  (member (op =) (keys thy ordered_group) "_infix_sqsubseteq");
val _ = check "the name of the view's component is no key of ordered_group"
  (not (member (op =) (keys thy ordered_group) "le"));
\<close>

context ordered_group
begin

ML \<open>
val ctxt = \<^context>;
val _ = check "the qualifier" (reads ctxt "ord" "ordered_group.ord \<S>");
val _ = check "the symbol of the view"
  (reads ctxt "x \<sqsubseteq> y" "order.le (ordered_group.ord \<S>) x y");
val _ = check "two levels of major parents"
  (reads ctxt "x \<otimes> y" "monoid.mult (group.monoid (ordered_group.group \<S>)) x y");
(*le is a name of order only: here nothing provides it, and it reads as Isabelle reads it, a
  variable (2.4)*)
val _ = check "a name that no structure here provides"
  (case Syntax.read_term ctxt "le x y" of
    Free ("le", _) $ Free ("x", _) $ Free ("y", _) => true
  | _ => false);
\<close>

end

text \<open>A view of a view, written in a subscript in the block (3.4): the structure written prints
  as the rest of the term, each name with the structure that it needs there (8.4).\<close>

concept 'a vo = vle :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
concept 'a vg = vc :: "'a set" + vord: "'a vo"
concept 'a vr = vrc :: "'a set" + vadd: "'a vg"

context vr
begin

ML \<open>
val ctxt = \<^context>;
val t = "vo.vle (vg.vord (vr.vadd \<S>)) x y";
val p = printed ctxt t;
val _ = check ("a view of a view, got: " ^ p) (p = "vle\<^bsub>vord\<^bsub>vadd\<^esub>\<^esub> x y");
val _ = check "it reads back" (reads ctxt p t);
\<close>

end


section \<open>A view whose where clause gives the field of a symbol\<close>

text \<open>An entry is in its normal form (3.1): the equations of the views composed in it apply, so
  the symbol of the view reads as what the where clause gives, and that prints as the symbol.\<close>

concept 'a nb = stuff :: "'a set" + plus2 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a nm = elems :: "'a set" + mul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<odot>\<close> 70)
concept 'a nr = "'a nb" + add: "'a nm" where elems = stuff  mul = plus2
concept 'a nrel = rel :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<lhd>\<close> 50)
concept 'a nw = "'a nb" + r: "'a nrel" where rel = "\<lambda>x y. plus2 x y = y"

context nr
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "the symbol of a view whose field the where clause gives a field"
  (reads ctxt "x \<odot> y" "plus2 x y");
val _ = check "a structure written in the index is used as written"
  (reads ctxt "x \<odot>\<^bsub>nr.add \<S>\<^esub> y" "nm.mul (nr.add \<S>) x y");
val _ = check "what the where clause gives prints as the symbol"
  (printed ctxt "plus2 (x::'a) y" = "x \<odot> y");
\<close>
end

context nw
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "the symbol of a view whose field the where clause gives a term"
  (reads ctxt "x \<lhd> y" "plus2 x y = y");
val _ = check "that term prints as the symbol" (printed ctxt "plus2 (x::'a) y = y" = "x \<lhd> y");
\<close>
end

text \<open>In a written structure only what reading puts in on the spot prints in notation (5.3 (d),
  8.4): the entry of \<open>\<lhd>\<close> uses its second operand twice, so there it prints as it stands.\<close>

consts nmf :: "bool \<Rightarrow> 'a nm"

context nw
begin
ML \<open>
val ctxt = \<^context>;
val t = Syntax.read_term ctxt "nm.mul (nmf (plus2 a b = b)) (x::'a) y";
val p = Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term ctxt) t);
val _ = check ("an entry that repeats an operand, in a subscript, got: " ^ p)
  (p = "x \<odot>\<^bsub>nmf (plus2 a b = b)\<^esub> y");
val _ = check "it reads back, the variables at their types"
  (Syntax.read_term (Variable.declare_term t ctxt) p aconv t);
\<close>
end

text \<open>The entries of an instance's table are in the normal form too: a symbol for a view's field
  in an instance context reads as what the where clause gives, and binding a symbol of the
  concept to the term that it already means is no other term.\<close>

concept_instance ix: "nat nr" where stuff = "UNIV" (transparent)  plus2 = "(+)" (transparent) by -

context ix
begin
notation "nm.mul (nr.add ix)" (infixl \<open>\<oplus>\<close> 65)
ML \<open>
val _ = check "a symbol for a view's field in an instance context"
  (reads \<^context> "(x::nat) \<oplus> y" "plus2 (x::nat) y");
\<close>
notation "nm.mul (nr.add ix)" (infixl \<open>\<odot>\<close> 70)
end


section \<open>Assumptions of the header\<close>

text \<open>An assumption of the header that says the structure, under views of major parents, brings
  the table of its concept, names and symbols, beside the major parent and in no order with it;
  where the owner of the type of the major parent's structure has a key name, it brings nothing
  on that key from a type above.  An assumption that says another structure brings symbols on
  keys that are not there yet, after the views, the first one first (6.3.2, 6.3.3).\<close>

concept 'a comm_monoid = "'a monoid"
  + assumes comm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"

context comm_monoid
begin
definition finprod :: "'a list \<Rightarrow> 'a" where "finprod xs = foldr mult xs one"
definition cpow :: "'a \<Rightarrow> 'a" where "cpow x = mult x x"
definition rk :: nat where "rk = 0"
definition cop (infixl \<open>\<odot>\<close> 70) where "cop x y = mult y x"
definition setmul :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set" (infixl \<open>\<oslash>\<close> 70)
  where "setmul A B = {mult x y | x y. x \<in> A \<and> y \<in> B}"
end

context group
begin
definition finprod :: "'a list \<Rightarrow> 'a" where "finprod xs = foldr (\<otimes>) xs \<one>"
definition gdiv (infixl \<open>\<oslash>\<close> 70) where "gdiv x y = x \<otimes> gi y"
end

text \<open>A refinement of group, whose assumption says the structure under the view of group's
  major parent: group, the owner of its type, has \<open>finprod\<close> and \<open>\<oslash>\<close>.\<close>

concept 'a comm_group = "'a group" + assumes cm: "comm_monoid \<S>"

ML \<open>
val thy = \<^theory>;
val comm_group = \<^const_name>\<open>comm_group\<close>;
val _ = check "an entry that both bring is one" (length (entry_terms thy comm_group "carrier") = 1);
val _ = check "the owner's key blocks the symbol from above, whatever its pattern"
  (length (entry_terms thy comm_group "_infix_oslash") = 1);
\<close>

context comm_group
begin

ML \<open>
val ctxt = \<^context>;
val _ = check "the owner's name blocks the name from above"
  (reads ctxt "finprod xs" "group.finprod \<S> xs");
val _ = check "a name that the assumption brings"
  (reads ctxt "cpow x" "comm_monoid.cpow (group.monoid \<S>) x");
val _ = check "a symbol that the assumption brings"
  (reads ctxt "x \<odot> y" "comm_monoid.cop (group.monoid \<S>) x y");
val _ = check "the owner's symbol" (reads ctxt "x \<oslash> y" "group.gdiv \<S> x y");
\<close>

definition qq :: nat where "qq = 1"

end

text \<open>A refinement's declaration is compared with what it gets by any route, an assumption of
  its header included (6.16): it cannot define a name that the assumption brings, and the concept
  of the assumption cannot then define a name that the refinement has.\<close>

ML \<open>
val _ = check "a refinement defines a name that its header brings"
  (refusal \<^theory> "context comm_group begin definition cpow :: \"'a \<Rightarrow> 'a\" where \"cpow x = x\" end" =
    SOME (cat_lines
      ["The name \"cpow\" is already bound to \"comm_monoid.cpow\" in concept \"comm_monoid\"",
       "Concept \"comm_group\" inherits this name and cannot define it again",
       "Please use a different name"]));
val _ = check "the concept of the assumption defines a name that the refinement has"
  (refusal \<^theory> "context comm_monoid begin definition qq :: nat where \"qq = 2\" end" =
    SOME (cat_lines
      ["The name \"qq\" is already bound to \"comm_group.qq\" in concept \"comm_group\"",
       "Concept \"comm_group\" inherits from \"comm_monoid\" and would then have two meanings for it",
       "Please use a different name"]));
\<close>

text \<open>An assumption on the type of the major parent's structure brings the keys that its owner
  has: here a symbol at another pattern.\<close>

concept 'a sgroup = "'a group" + assumes sg: "True"

context sgroup
begin
definition ssdiv :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set" (infixl \<open>\<oslash>\<close> 70) where "ssdiv A B = A \<inter> carrier"
end

concept 'a sg2 = "'a group" + assumes s: "sgroup \<S>"

context sg2
begin

ML \<open>
val ctxt = \<^context>;
val _ = check "a symbol on a key of the owner from the type of the major parent"
  (reads ctxt "(A::'a set) \<oslash> B" "sgroup.ssdiv \<S> A B");
val _ = check "and the owner's" (reads ctxt "(x::'a) \<oslash> y" "group.gdiv \<S> x y");
\<close>

end

text \<open>The same in a concept with a type of its own: the assumption says the structure under the
  view to the major parent's type, which is not a type above it, so nothing is blocked.\<close>

concept 'a og = "'a group" + ord: "'a order" + assumes s: "sgroup \<S>"

context og
begin

ML \<open>
val ctxt = \<^context>;
val _ = check "an edge under a view to the major parent's type"
  (reads ctxt "(A::'a set) \<oslash> B" "sgroup.ssdiv (og.group \<S>) A B");
val _ = check "and the owner's, under the view" (reads ctxt "(x::'a) \<oslash> y" "group.gdiv (og.group \<S>) x y");
\<close>

end

text \<open>The major parent and an assumption bring a key that the owner does not have, with two
  terms: both stay, and reading the key is ambiguous.\<close>

concept 'a fg_group = "'a group" + assumes fin: "finite carrier"

context fg_group
begin
definition rk :: nat where "rk = card carrier"
definition fop (infixl \<open>\<odot>\<close> 70) where "fop x y = x \<otimes> y"
end

concept 'a fg_comm_group = "'a fg_group" + assumes cm: "comm_monoid \<S>"

context fg_comm_group
begin

ML \<open>
val ctxt = \<^context>;
val rk = message (fn () => Syntax.read_term ctxt "rk");
val fop = message (fn () => Syntax.read_term ctxt "(x::'a) \<odot> y");
(*the second candidate line, "comm_monoid.rk  : nat", does not read back: a gap of the printing
  of candidate lines (section 13, "读不回的候选行"), left to the printing step*)
val _ = check "a name with two terms"
  (case rk of
    SOME m =>
      let val ls = split_lines m in
        length ls = 5 andalso
        take 3 ls = ["Ambiguous name \"rk\"", "Candidates:", "  rk\<^bsub>fg_group \<S>\<^esub>  : nat"] andalso
        List.last ls = "Please write one of the above terms"
      end
  | NONE => false);
val _ = check "a symbol with two terms on one key: the text of two meanings"
  (fop = SOME (cat_lines
    ["Ambiguous notation \"\<odot>\"",
     "Candidates:",
     "  fop  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "  cop  : 'a \<Rightarrow> 'a \<Rightarrow> 'a",
     "Please write one of the above terms"]));
val _ = check "a name that only the assumption brings" (reads ctxt "cpow x" "comm_monoid.cpow (group.monoid \<S>) x");
val _ = check "the owner's name" (reads ctxt "finprod xs" "group.finprod \<S> xs");
\<close>

end

text \<open>Assumptions that say other structures: symbols only, on keys not there yet, after the
  views, the first assumption first.\<close>

consts quot :: "'s \<Rightarrow> 'a set \<Rightarrow> 'a set group"
consts rev_order :: "'s \<Rightarrow> 'a order"

concept 'a qgroup = "'a group" + qn :: "'a set" + qm :: "'a set" + ord: "'a order"
  + assumes q1: "group (quot \<S> qn)" and q2: "group (quot \<S> qm)"
    and o2: "order (rev_order \<S> :: 'a order)"

ML \<open>
val thy = \<^theory>;
val qgroup = \<^const_name>\<open>qgroup\<close>;
val _ = check "no name from another structure" (not (member (op =) (keys thy qgroup) "le"));
\<close>

context qgroup
begin

ML \<open>
val ctxt = \<^context>;
val _ = check "the element operation"
  (reads ctxt "(x::'a) \<otimes> y" "monoid.mult (group.monoid (qgroup.group \<S>)) x y");
val _ = check "the operation of the first assumption"
  (reads ctxt "(A::'a set) \<otimes> B" "monoid.mult (group.monoid (quot \<S> (qgroup.qn \<S>))) A B");
val _ = check "the view before the assumption"
  (reads ctxt "(x::'a) \<sqsubseteq> y" "order.le (qgroup.ord \<S>) x y");
val _ = check "the name of the structure itself"
  (reads ctxt "carrier" "monoid.carrier (group.monoid (qgroup.group \<S>))");
\<close>

end

text \<open>A nested concept instance, with parameters or without, writes only its name into the table
  of its host; no symbol of its concept comes with it (3.6).  Its operations are written with its
  structure, under a mark naming it, in its instance context, or bare after a notation line in
  the host's block.\<close>

concept 'a pt = pt_carrier :: "'a set" + pmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes pt_triv: "True"

setup \<open>symbol \<^const_name>\<open>pt\<close> "pmul" (infixl_ "\<otimes>" 70)\<close>

concept 'a hg = "'a group" + assumes hg_triv: "True"

concept_instance (in hg) pwp: pt
  where pt_carrier = "Pow (monoid.carrier (group.monoid \<S>))" (transparent)  pmul = "\<lambda>A B. A \<union> B" (transparent)
  by -

concept_instance (in hg) pwq: pt
  where pt_carrier = "{}" (transparent)  pmul = "\<lambda>(A::'a set) B. A \<inter> B" (transparent)
  by -

concept 'a hg2 = "'a hg" + assumes hg2_triv: "True"

ML \<open>
(*s refused by Isabelle's type inference: the one candidate, at another pattern, is put in at
  once (5.3 (d))*)
fun type_clash ctxt name s =
  let val m = message (fn () => Syntax.read_term ctxt s) in
    check (name ^ ", got: " ^ the_default "no error" m)
      (case m of SOME m' => String.isPrefix "Type unification failed" m' | NONE => false)
  end;
\<close>

context hg
begin

ML \<open>
val ctxt = \<^context>;
val _ = check "the element operation" (reads ctxt "(x::'a) \<otimes> y" "monoid.mult (group.monoid \<S>) x y");
val _ = type_clash ctxt "no symbol from the instances: the operation on sets is refused"
  "(A::'a set) \<otimes> B";
val _ = check "the instance's operation, its structure written"
  (reads ctxt "A \<otimes>\<^bsub>pwp\<^esub> B" "pt.pmul (hg.pwp \<S>) A B");
val _ = check "the name of the instance" (reads ctxt "pwp" "hg.pwp \<S>");
val _ = check "no name from the instance: Isabelle's reading, a variable (2.4)"
  (case Syntax.read_term ctxt "pt_carrier" of Free ("pt_carrier", _) => true | _ => false);
val _ = check "a mark on the instance: its symbol bare"
  (Syntax.read_prop ctxt "pt pwp \<lbrakk>structure\<rbrakk> \<Longrightarrow> (A::'a set) \<otimes> B = B" aconv
    Syntax.read_prop ctxt "pt (hg.pwp \<S>) \<Longrightarrow> pt.pmul (hg.pwp \<S>) A B = B");
val _ = check "a mark on the instance: the block's symbol at the element type"
  (Syntax.read_prop ctxt "pt pwp \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<otimes> y = y" aconv
    Syntax.read_prop ctxt "pt (hg.pwp \<S>) \<Longrightarrow> monoid.mult (group.monoid \<S>) x y = y");
val _ =
  let val p = printed ctxt "pt.pmul (hg.pwp \<S>) (A::'a set) B" in
    check ("the instance's operation prints with its structure written, in the block's names " ^
        "(8.4), got: " ^ p)
      (p = "A \<otimes>\<^bsub>pwp\<^esub> B")
  end;
(*the structure written prints as the rest of the term (8.4)*)
val _ =
  let val p = printed ctxt "pt.pt_carrier (hg.pwp \<S>)" in
    check ("a name of the instance's concept, got: " ^ p) (p = "pt_carrier\<^bsub>pwp\<^esub>");
    check "it reads back" (reads ctxt p "pt.pt_carrier (hg.pwp \<S>)")
  end;
(*show_concepts: no form without a structure, inside the subscript too (8.6)*)
val _ =
  let
    val show = Config.put Concept_View_Step.show_concepts true ctxt;
    val p = printed show "pt.pmul (hg.pwp \<S>) (A::'a set) B";
  in
    check ("show_concepts, got: " ^ p) (p = "A \<otimes>\<^bsub>pwp\<^bsub>\<S>\<^esub>\<^esub> B");
    check "it reads back" (reads ctxt p "pt.pmul (hg.pwp \<S>) A B")
  end;
\<close>

end

context hg2
begin

ML \<open>
val ctxt = \<^context>;
val _ = type_clash ctxt "below the host: the operation on sets is refused" "(A::'a set) \<otimes> B";
val _ = check "below the host, the instance's structure written"
  (reads ctxt "A \<otimes>\<^bsub>pwp\<^esub> B" "pt.pmul (hg.pwp \<S>) A B");
\<close>

end

text \<open>In the instance context the instance's symbols and names read bare, the host's after them
  (4.7 item 5).\<close>

context hg.pwp
begin

ML \<open>
val ctxt = \<^context>;
val _ = check "the instance's symbol in its context"
  (reads ctxt "(A::'a set) \<otimes> B" "pt.pmul (hg.pwp \<S>) A B");
val _ = check "the host's symbol in the instance context"
  (reads ctxt "(x::'a) \<otimes> y" "monoid.mult (group.monoid \<S>) x y");
val _ = check "the instance's name in its context" (reads ctxt "pt_carrier" "pt.pt_carrier (hg.pwp \<S>)");
\<close>

end

text \<open>A notation line in the host's block gives an operation of the instance a bare symbol: an own
  declaration of the host (3.3 item 1, 3.7), read in its block and below it.\<close>

context hg
begin

notation "(\<otimes>\<^bsub>pwp\<^esub>)" (infixl \<open>\<otimes>\<close> 70)

ML \<open>
val ctxt = \<^context>;
val _ = check "after the notation line, the instance's operation bare"
  (reads ctxt "(A::'a set) \<otimes> B" "pt.pmul (hg.pwp \<S>) A B");
val _ = check "after the notation line, the element operation"
  (reads ctxt "(x::'a) \<otimes> y" "monoid.mult (group.monoid \<S>) x y");
val _ =
  let val p = printed ctxt "pt.pmul (hg.pwp \<S>) (A::'a set) B" in
    check ("after the notation line, the instance's operation prints bare, got: " ^ p) (p = "A \<otimes> B")
  end;
\<close>

end

context hg2
begin

ML \<open>
val ctxt = \<^context>;
val _ = check "below the host, after its notation line"
  (reads ctxt "(A::'a set) \<otimes> B" "pt.pmul (hg.pwp \<S>) A B");
val _ =
  let val p = printed ctxt "pt.pmul (hg.pwp \<S>) (A::'a set) B" in
    check ("below the host, after its notation line, it prints bare, got: " ^ p) (p = "A \<otimes> B")
  end;
\<close>

end

text \<open>An instance of the concept itself, at another type: its operations too are written with its
  structure.\<close>

concept_instance (in pt) ppt: pt
  where pt_carrier = "Pow (pt.pt_carrier \<S>)" (transparent)  pmul = "\<lambda>A B. A \<union> B" (transparent)
  by -

context pt
begin

ML \<open>
val ctxt = \<^context>;
val _ = check "the concept's own operation" (reads ctxt "(x::'a) \<otimes> y" "pt.pmul \<S> x y");
val _ = type_clash ctxt "the operation on sets is refused" "(A::'a set) \<otimes> B";
val _ = check "an instance of the concept itself, its structure written"
  (reads ctxt "A \<otimes>\<^bsub>ppt\<^esub> B" "pt.pmul (pt.ppt \<S>) A B");
\<close>

end

text \<open>Nor do the symbols of a host's instances come to a concept below the host: in the block of
  pq, below pt, the operation on sets is that of pq's assumption on another structure.  In the
  block of pr, the host of py, a bare \<open>\<otimes>\<close> has no candidate; the structure is written.\<close>

consts pset :: "'a pt \<Rightarrow> 'a set pt"
axiomatization where pt_pset: "pt (pset X)" and concept_pset: "concept (pset X)"

concept 'a pq = "'a pt" + assumes q: "pt (pset \<S>)"
concept 'a pr = pr_carrier :: "'a set" + assumes pr_triv: "True"

concept_instance (in pr) py: pq
  where pt_carrier = "pr.pr_carrier \<S>" (transparent)  pmul = "\<lambda>(x::'a) z. x" (transparent)
  by (simp_all add: pt_pset concept_pset)

context pq
begin
ML \<open>
val _ = check "in pq's block, from its assumption"
  (reads \<^context> "(A::'a set) \<otimes> B" "pt.pmul (pset \<S>) A B");
\<close>
end

context pr
begin
ML \<open>
val ctxt = \<^context>;
val _ =
  ["(A::'a set) \<otimes> B", "(x::'a) \<otimes> z"] |> List.app (fn s =>
    let val m = message (fn () => Syntax.read_term ctxt s) in
      check ("no candidate in the host's block: " ^ s ^ ", got: " ^ the_default "no error" m)
        (m = SOME (no_structure "\<otimes>"))
    end);
val _ = check "the instance's operation, its structure written"
  (reads ctxt "x \<otimes>\<^bsub>py\<^esub> z" "pt.pmul (pr.py \<S>) x z");
val _ = check "the instance's operation on sets, its concept written with it"
  (reads ctxt "(A::'a set) \<otimes>\<^bsub>pq py\<^esub> B" "pt.pmul (pset (pr.py \<S>)) A B");
\<close>
end

text \<open>Nor by type: on a structure of pr outside a block, \<open>\<otimes>\<close> written with the structure is
  refused, as pr's table has no \<open>\<otimes>\<close> (5.4).\<close>

ML \<open>
val (_, ctxt) =
  Proof_Context.add_fixes [(\<^binding>\<open>P\<close>, SOME \<^typ>\<open>'a pr\<close>, NoSyn)]
    (Variable.set_body true \<^context>);
val by_type = message (fn () => Syntax.read_term ctxt "x \<otimes>\<^bsub>P\<^esub> z");
val _ = keep "by type on P :: 'a pr: x \<otimes>\<^bsub>P\<^esub> z" by_type;
val _ = check ("by type on the host's type: refused, got: " ^ the_default "no error" by_type)
  (by_type =
    SOME "Notation \"\<otimes>\<^bsub>P\<^esub>\" cannot be resolved: no concept with the type \"'a pr\" of \"P\" provides \"\<otimes>\"");
\<close>

text \<open>An instance in the block of a parent gives a refinement below it no entry: the refinement may
  bind its key at the instance's type (3.7 rule 1).\<close>

concept 'a rq = "'a pt" + assumes rq_triv: "True"

context rq
begin
definition rqop (infixl \<open>\<star>\<close> 70) where "rqop x y = pmul x y"
end

concept_instance (in pt) prq: rq
  where pt_carrier = "Pow (pt.pt_carrier \<S>)" (transparent)  pmul = "\<lambda>A B. A \<inter> B" (transparent)
  by -

ML \<open>
val rqs_refusal = refusal \<^theory>
  "context rq begin definition rqs :: \"'a set \<Rightarrow> 'a set \<Rightarrow> 'a set\" (infixl \"\<star>\" 70) where \"rqs A B = A \<union> B\" end";
val _ = check ("a refinement binds a key at the type of its parent's instance: accepted; " ^ the_default "" rqs_refusal)
  (is_none rqs_refusal);
\<close>

text \<open>The same for an instance of the refinement itself.\<close>

concept 'a rp = "'a pt" + assumes rp_triv: "True"

context rp
begin
definition rop (infixl \<open>\<odot>\<close> 70) where "rop x y = pmul y x"
end

concept_instance (in rp) prp: rp
  where pt_carrier = "Pow (pt.pt_carrier \<S>)" (transparent)  pmul = "\<lambda>A B. A \<union> B" (transparent)
  by -

ML \<open>
val rsop_refusal = refusal \<^theory>
  "context rp begin definition rsop :: \"'a set \<Rightarrow> 'a set \<Rightarrow> 'a set\" (infixl \"\<odot>\" 70) where \"rsop A B = A \<inter> B\" end";
val _ = check ("a refinement binds a key at the type of its own instance: accepted; " ^ the_default "" rsop_refusal)
  (is_none rsop_refusal);
\<close>

text \<open>A refinement with an instance of itself on sets, and a key that it declares on elements and on
  sets: bare, the key reads the refinement's own; the instance's operation is written with its
  structure.\<close>

concept 'a rs = "'a pt" + assumes rs_triv: "True"

context rs
begin
definition qsop :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set" (infixl \<open>\<circledast>\<close> 70) where "qsop A B = A \<inter> B"
definition qop (infixl \<open>\<circledast>\<close> 70) where "qop x y = pmul y x"
end

concept_instance (in rs) prs: rs
  where pt_carrier = "Pow (pt.pt_carrier \<S>)" (transparent)  pmul = "\<lambda>A B. A \<union> B" (transparent)
  by -

context rs
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "the refinement's own on sets"
  (reads ctxt "(A::'a set) \<circledast> B" "rs.qsop (A::'a set) B");
val _ = check "the instance's, its structure written"
  (reads ctxt "(A::'a set) \<circledast>\<^bsub>prs\<^esub> B" "rs.qop (rs.prs \<S>) A B");
val _ = check "the element operation" (reads ctxt "(x::'a) \<circledast> y" "rs.qop \<S> x y");
\<close>
end

text \<open>An instance does not carry the later declarations of its concept: pt declaring a key that
  rg, the host of an instance of pt, has declared on sets is not refused; a key that pt declares
  after the instances has no candidate in the blocks of rg and hg, hosts of instances of pt.\<close>

concept 'a rg = "'a group" + assumes rg_triv: "True"

context rg
begin
definition rgs :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set" (infixl \<open>\<boxtimes>\<close> 70) where "rgs A B = A \<union> B"
end

concept_instance (in rg) prg: pt
  where pt_carrier = "Pow (monoid.carrier (group.monoid \<S>))" (transparent)  pmul = "\<lambda>A B. A \<union> B" (transparent)
  by -

ML \<open>
val _ = check "the instance's concept declares the key afterwards: accepted"
  (is_none (refusal \<^theory>
      "context pt begin definition ptb (infixl \"\<boxtimes>\" 70) where \"ptb x y = pmul x y\" end"));
\<close>

context pt
begin
definition ptc (infixl \<open>\<bowtie>\<close> 70) where "ptc x y = pmul x y"
end

ML \<open>
fun no_later_key what ctxt =
  let val m = message (fn () => Syntax.read_term ctxt "(A::'a set) \<bowtie> B") in
    check (what ^ ": a key of pt declared after the instance, got: " ^ the_default "no error" m)
      (m = SOME (no_structure "\<bowtie>"))
  end;
\<close>

context rg begin ML \<open>no_later_key "the host rg" \<^context>\<close> end

context hg
begin
ML \<open>
val ctxt = \<^context>;
val _ = no_later_key "the host hg, after its notation line" ctxt;
val _ = check "the later key with the instance's structure written"
  (reads ctxt "A \<bowtie>\<^bsub>pwp\<^esub> B" "pt.ptc (hg.pwp \<S>) A B");
\<close>
end

text \<open>The instance context gets the concept's later keys (3.6, 4.7 item 5).\<close>

context hg.pwp
begin
ML \<open>
val _ = check "the later key in the instance context"
  (reads \<^context> "(A::'a set) \<bowtie> B" "pt.ptc (hg.pwp \<S>) A B");
\<close>
end

text \<open>Nor does an assumption of a refinement's header on another structure fill a key the
  refinement has declared: another concept's declaration that would reach the key only that way
  is not refused either (3.3 item 3; 3.7).\<close>

concept 'a pu = pu_carrier :: "'a set" + pumul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes pu_triv: "True"

consts puset :: "'a pu \<Rightarrow> 'a set pu"
axiomatization where pu_puset: "pu (puset X)" and concept_puset: "concept (puset X)"

concept 'a pv = "'a pu" + assumes v: "pu (puset \<S>)"

context pv
begin
definition pvs :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set" (infixl \<open>\<boxdot>\<close> 70) where "pvs A B = A \<inter> B"
end

ML \<open>
val pud_refusal = refusal \<^theory>
  "context pu begin definition pud (infixl \"\<boxdot>\" 70) where \"pud x y = pumul x y\" end";
val _ = check ("the assumption's concept declares the key afterwards: accepted; " ^ the_default "" pud_refusal)
  (is_none pud_refusal);
\<close>

text \<open>Where it reaches the refinement through that assumption on a more general pattern than the
  refinement's own, it is a rebinding (3.7 rule 1), refused in either order.\<close>

context pv
begin
definition pvn :: "nat \<Rightarrow> 'a set \<Rightarrow> 'a set" (infixr \<open>\<boxminus>\<close> 70) where "pvn n A = A"
end

context pu
begin
definition pub :: "'b \<Rightarrow> 'a \<Rightarrow> 'a" (infixr \<open>\<boxplus>\<close> 70) where "pub n x = pumul x x"
end

ML \<open>
val _ = check "the refinement first, then the assumption's concept, on a more general pattern: refused"
  (is_some (refusal \<^theory>
    "context pu begin definition pua :: \"'b \<Rightarrow> 'a \<Rightarrow> 'a\" (infixr \"\<boxminus>\" 70) where \"pua n x = pumul x x\" end"));
val _ = check "the assumption's concept first, then the refinement: refused"
  (is_some (refusal \<^theory>
    "context pv begin definition pvm :: \"nat \<Rightarrow> 'a set \<Rightarrow> 'a set\" (infixr \"\<boxplus>\" 70) where \"pvm n A = A\" end"));
\<close>

text \<open>No symbol from an instance, with parameters or without: one declared in the block with a
  condition, in its own proof and after it, its name read as the instance in its own proof (3.7)
  and right after the declaration; and one with \<open>(in C)\<close> and a parameter (3.6).\<close>

concept 'a hb = "'a group" + assumes hb_triv: "True"

context hb
begin

concept_instance pwb: pt
  where pt_carrier = "Pow (monoid.carrier (group.monoid \<S>))" (transparent)  pmul = "\<lambda>A B. A \<union> B" (transparent)
  if c: "finite (monoid.carrier (group.monoid \<S>))"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "in its own proof, the block's symbols"
      (reads ctxt "(x::'a) \<otimes> y" "monoid.mult (group.monoid \<S>) x y");
    val _ = type_clash ctxt "in its own proof, not the instance's" "(A::'a set) \<otimes> B";
    (*the name is written into the table where the constant is defined, before the proof (3.7)*)
    val pwb_read =
      (case Exn.result (fn () => Syntax.read_term ctxt "pwb") () of
        Exn.Res t => "reads " ^ ML_Syntax.print_term t
      | Exn.Exn exn => "refused: " ^ Protocol_Message.clean_output (Runtime.exn_message exn));
    val _ = keep "the name pwb in its own proof" (SOME pwb_read);
    val _ = check ("in its own proof, the name is the instance, got: " ^ pwb_read)
      (the_default false (try (reads ctxt "pwb") "hb.pwb \<S>"));
  \<close>
qed

ML \<open>
val _ = check "the name, right after the declaration" (reads \<^context> "pwb" "hb.pwb \<S>");
\<close>

end

concept 'a hpp = "'a group" + assumes hpp_triv: "True"

concept_instance (in hpp) pwh: pt
  where pt_carrier = "Pow H" (transparent)  pmul = "\<lambda>A B. A \<union> B" (transparent)
  for H :: "'a set"
  by -

ML \<open>
val _ =
  let val n = length (entry_terms \<^theory> \<^const_name>\<open>group\<close> "_infix_otimes") in
    check "no symbol from an instance, with parameters or without"
      (n > 0 andalso
        forall (fn c => length (entry_terms \<^theory> c "_infix_otimes") = n)
          [\<^const_name>\<open>hb\<close>, \<^const_name>\<open>hpp\<close>])
  end;
\<close>

text \<open>An instance's own rewrites read its name as the new instance too (3.7).\<close>

context hb
begin

concept_instance pwr: pt
  where pt_carrier = "{}" (transparent)  pmul = "\<lambda>(A::'a set) B. A \<inter> B" (transparent)
  rewrites e: "pt.ptc pwr A B = A \<inter> B"
  by (simp add: pt.ptc_def)

end

ML \<open>
val _ = check "in its own rewrites, the name is the instance"
  (case try (HOLogic.dest_eq o HOLogic.dest_Trueprop o Logic.strip_imp_concl)
      (Thm.prop_of @{thm hb.pwr.e}) of
    SOME (Const (\<^const_name>\<open>pt.ptc\<close>, _) $ (Const (\<^const_name>\<open>hb.pwr\<close>, _) $ _) $ _ $ _, _) =>
      true
  | _ => false);
\<close>

text \<open>A declaration whose values give an equality, in two commands: the name is in the table from
  the end of concept_instance (3.7).  It reads as the instance in between and in the proof of
  satisfies_concept_axioms, in a block entered again; in between, a refinement below the host
  cannot define it.\<close>

concept 'a hb3 = "'a hb" + assumes hb3_triv: "True"

context hb
begin

concept_instance pwt: pt
  where pt_carrier = "{}"  pmul = "\<lambda>(A::'a set) B. A \<inter> B"  pt_carrier = "{} \<union> {}"
  by simp

ML \<open>
val _ = check "between the two commands, the name is the instance"
  (reads \<^context> "pwt" "hb.pwt \<S>");
\<close>

end

ML \<open>
val _ = check "between the two commands, a refinement below the host defines the name"
  (refusal \<^theory> "context hb3 begin definition pwt :: nat where \"pwt = 0\" end" =
    SOME (cat_lines
      ["The name \"pwt\" is already bound to \"hb.pwt\" in concept \"hb\"",
       "Concept \"hb3\" inherits this name and cannot define it again",
       "Please use a different name"]));
\<close>

context hb
begin

satisfies_concept_axioms
proof -
  ML_val \<open>
    val _ = check "in the proof of satisfies_concept_axioms, the name is the instance"
      (reads \<^context> "pwt" "hb.pwt \<S>");
  \<close>
qed

end

text \<open>In one declaration the name keeps its meaning from before the declaration where it is read
  before the constant exists, here in where, and is the new instance in rewrites (3.7): an
  instance in a concept that owns its type, named as a definition of its major parent (C 7.2).\<close>

concept 'a bm = bm_carrier :: "'a set" + assumes bm_triv: "True"

context bm
begin
definition bpart :: "'a set" where "bpart = bm_carrier"
end

concept 'a bg = "'a bm" + bg_one :: 'a + assumes bg_triv: "True"

context bg
begin

concept_instance bpart: pt
  where pt_carrier = "{bpart}" (transparent)  pmul = "\<lambda>(A::'a set) B. A \<inter> B" (transparent)
  rewrites e: "pt.ptc bpart A B = A \<inter> B"
  by (simp add: pt.ptc_def)

end

ML \<open>
val _ = check "in where, the name as before the declaration: the major parent's definition"
  (Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>bm.bpart\<close>)
    (Thm.prop_of @{thm bg.bpart.pt_carrier}));
val _ = check "in rewrites, the name is the new instance"
  (case try (HOLogic.dest_eq o HOLogic.dest_Trueprop o Logic.strip_imp_concl)
      (Thm.prop_of @{thm bg.bpart.e}) of
    SOME (Const (\<^const_name>\<open>pt.ptc\<close>, _) $ (Const (\<^const_name>\<open>bg.bpart\<close>, _) $ _) $ _ $ _, _) =>
      true
  | _ => false);
\<close>

text \<open>Declaring an instance changes no reading, in the host's block and below it (3.6): a borrowed
  stock symbol on the instance's type stays the type's own constant, and the host's own symbol
  still needs no type on its operands.  The tables gain the instance's name only.\<close>

concept 'a pl = pl_le :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<le>\<close> 50)
  + pl_mul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<otimes>\<close> 70) + assumes pl_triv: "True"

concept 'a hc = "'a group" + assumes hc_triv: "True"
concept 'a hc2 = "'a hc" + assumes hc2_triv: "True"

ML \<open>
(*texts with what they read as in the blocks of hc and hc2, before and after the instance hcl*)
val unchanged =
  [("(A::'a set) \<le> B", "less_eq (A::'a set) B"),
   ("x \<otimes> y = y", "monoid.mult (group.monoid \<S>) x y = y")];
fun reads_unchanged what ctxt =
  List.app (fn (s, e) => check (what ^ ": " ^ s) (reads ctxt s e)) unchanged;
val tables_before =
  map (fn c => (c, Concept_Notation.table \<^theory> c)) [\<^const_name>\<open>hc\<close>, \<^const_name>\<open>hc2\<close>];
\<close>

context hc begin ML \<open>reads_unchanged "the host, before the instance" \<^context>\<close> end
context hc2 begin ML \<open>reads_unchanged "below the host, before the instance" \<^context>\<close> end

concept_instance (in hc) hcl: pl
  where pl_le = "\<lambda>(A::'a set) B. B \<subseteq> A" (transparent)  pl_mul = "\<lambda>A B. A \<union> B" (transparent)
  by -

context hc begin ML \<open>reads_unchanged "the host, after the instance" \<^context>\<close> end
context hc2 begin ML \<open>reads_unchanged "below the host, after the instance" \<^context>\<close> end

ML \<open>
fun same_entry (e1: Concept_Notation.entry, e2: Concept_Notation.entry) =
  #key e1 = #key e2 andalso #term e1 aconv #term e2 andalso #pattern e1 = #pattern e2 andalso
  #category e1 = #category e2 andalso #concept e1 = #concept e2;
val _ =
  tables_before |> List.app (fn (c, before) =>
    let
      val (name, rest) =
        List.partition (fn e => #key e = "hcl") (Concept_Notation.table \<^theory> c);
    in
      check ("the table of " ^ c ^ ": the instance's name added, nothing else")
        (length name = 1 andalso eq_list same_entry (rest, before))
    end);
\<close>

text \<open>Assumptions of the header that are no concept fact as a whole give nothing: under a premise,
  closed by \<open>\<And>\<close>; an equation of the meta-logic is read and printed with no exception.\<close>

concept 'a hgx = "'a group" + assumes h: "finite carrier \<Longrightarrow> comm_monoid \<S>"
concept 'a hgq = "'a group" + assumes h: "\<And>N :: 'a set. group (quot \<S> N)"
concept 'a hgu = "'a group" + assumes u: "mult one one \<equiv> one"

ML \<open>
val thy = \<^theory>;
val _ = check "under a premise: no symbol of comm_monoid"
  (keys thy \<^const_name>\<open>hgx\<close> = keys thy \<^const_name>\<open>group\<close>);
val _ = check "closed by \<And>: no symbol on the sets"
  (length (entry_terms thy \<^const_name>\<open>hgq\<close> "_infix_otimes") =
    length (entry_terms thy \<^const_name>\<open>group\<close> "_infix_otimes"));
\<close>

context hgu
begin

ML \<open>
val ctxt = \<^context>;
val _ = check "an equation of the meta-logic: read" (reads ctxt "(x::'a) \<otimes> y" "monoid.mult (group.monoid \<S>) x y");
val _ = check "an equation of the meta-logic: printed"
  (can (Syntax.string_of_term ctxt) (Syntax.read_term ctxt "(x::'a) \<otimes> y"));
\<close>

end


section \<open>Outside a block\<close>

ML \<open>
val ctxt = \<^context>;
val _ = check "a symbol without a structure"
  (message (fn () => Syntax.read_term ctxt "x \<otimes> y") = SOME (no_structure "\<otimes>"));
val _ = check "a name without a structure: Isabelle's reading, a variable (2.4)"
  (case Syntax.read_term ctxt "x \<in> carrier" of
    Const (\<^const_name>\<open>Set.member\<close>, _) $ Free ("x", _) $ Free ("carrier", _) => true
  | _ => false);
(*with a position: the place of the symbol*)
val _ =
  (case message (fn () => Syntax.read_term ctxt (Syntax.implode_input \<open>x \<otimes> y\<close>)) of
    SOME msg =>
      check "the position of the symbol"
        (String.isPrefix "Notation \"\<otimes>\" (line " msg andalso
          String.isSubstring ") cannot be resolved: no implicit structure here provides it" msg)
  | NONE => error "Table_Test: failed: no error");
(*long names are the constants*)
val _ = check "a long name" (can (Syntax.read_term ctxt) "monoid.carrier M");
\<close>


section \<open>Names that no structure provides (2.4)\<close>

text \<open>A bare name that no structure provides reads as Isabelle reads it.  A command that closes its
  propositions over their free variables before the check closes such a name too; where a
  structure reads the name, the \<open>\<And>\<close> it added is removed, so neither a variable nor a type variable
  is left of it.\<close>

fun nz :: "nat \<Rightarrow> nat set \<Rightarrow> bool" where "nz n carrier = (n \<in> carrier)"
inductive iz :: "nat set \<Rightarrow> bool" where "iz carrier"

ML \<open>
fun var_names th = map (#1 o #1) (Term.add_vars (Thm.prop_of th) []);
val _ = check "fun outside a block: a clause variable named like a key"
  (member (op =) (var_names (hd @{thms nz.simps})) "carrier");
val _ = check "inductive outside a block: a clause variable named like a key"
  (member (op =) (var_names (hd @{thms iz.intros})) "carrier");
\<close>

context monoid
begin
fun cpw :: "'a \<Rightarrow> nat \<Rightarrow> 'a" where
  "cpw x 0 = x"
| "cpw x (Suc n) = mult x (cpw x n)"
fun cml :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" where "cml x le = mult x le"
inductive cmi :: "'a \<Rightarrow> bool" where "x \<in> carrier \<Longrightarrow> cmi x" | "cmi x \<Longrightarrow> cmi (mult x x)"

ML \<open>
(*no variable and no type variable of a name that the block's structure reads: the rule, as the
  block exports it, has the type variable 'a only*)
fun clean names th =
  let val prop = Thm.prop_of th in
    not (exists (member (op =) names) (var_names th)) andalso
      map (#1 o #1) (Term.add_tvars prop []) @ map #1 (Term.add_tfrees prop []) = ["'a"]
  end;
val _ = check "fun in a block: a field name read by the structure leaves nothing"
  (forall (clean ["mult"]) @{thms cpw.simps});
val _ = check "fun in a block: a field name and a variable named like a key in one clause"
  (clean ["mult"] (hd @{thms cml.simps}) andalso member (op =) (var_names (hd @{thms cml.simps})) "le");
val _ = check "inductive in a block"
  (forall (clean ["mult", "carrier"]) @{thms cmi.intros});
\<close>
end

text \<open>A header: a key that nothing provides there is closed as a variable.\<close>

concept 'a hz = "'a group" + assumes hz_le: "\<And>x::'a. le x x \<longrightarrow> x \<in> carrier"

ML \<open>
fun abs_names (Abs (x, _, b)) = x :: abs_names b
  | abs_names (t $ u) = abs_names t @ abs_names u
  | abs_names _ = [];
val _ =
  let
    val prop = Thm.prop_of @{thm hz.hz_le};
    val names = map (#1 o #1) (Term.add_vars prop []) @ abs_names prop;
  in
    check "a header: le a variable of the assumption, carrier read by the structure"
      (member (op =) names "le" andalso not (member (op =) names "carrier"))
  end;
\<close>

text \<open>A locale sees the name as a free variable of its assumption, as it sees another name that
  is no key; a \<open>fixes\<close> of it after the assumption is refused as for that name.\<close>

locale lz = fixes x :: nat assumes lz: "x \<in> carrier"
locale lzx = fixes x :: nat assumes lzx: "x \<in> carrierx"

ML \<open>
(*lzx's parameter, assumption and predicate under lz's names*)
fun renamed t =
  Term.map_aterms
    (fn Var (("carrierx", i), T) => Var (("carrier", i), T)
      | Free ("carrierx", T) => Free ("carrier", T)
      | Const (c, T) => Const (if c = \<^const_name>\<open>lzx\<close> then \<^const_name>\<open>lz\<close> else c, T)
      | t => t) t;
val _ = check "a locale: as for another name"
  (map (#1 o #1) (Locale.params_of \<^theory> \<^locale>\<open>lz\<close>) =
    map ((fn "carrierx" => "carrier" | n => n) o #1 o #1) (Locale.params_of \<^theory> \<^locale>\<open>lzx\<close>)
  andalso Thm.prop_of @{thm lz.lz} aconv renamed (Thm.prop_of @{thm lzx.lzx}));
fun fixes_after name =
  refusal \<^theory> ("locale " ^ name ^ "_l = assumes \"(0::nat) \<in> " ^ name ^ "\" fixes " ^ name ^ " :: \"nat set\"");
val _ = check "a locale: the fixes after the assumption, as for another name"
  (fixes_after "carrier" = SOME "Duplicate fixed variable(s): \"carrier\"" andalso
    fixes_after "carrierx" = SOME "Duplicate fixed variable(s): \"carrierx\"");
\<close>

text \<open>A definition whose constant is named like a key that nothing provides.\<close>

definition "le (x::nat) y = (x \<le> y)"

ML \<open>
val _ = check "a definition of a constant named like a key"
  (can (Sign.the_const_type \<^theory>) \<^const_name>\<open>le\<close>);
\<close>

text \<open>Whether the name reads as a free variable is decided where it is parsed, as Isabelle decides it:
  a locale parses its assumption before the \<open>fixes\<close> after it, so the assumption reads the
  constant.\<close>

locale le_l = assumes le_l: "le (0::nat) 1" fixes le :: "nat \<Rightarrow> nat \<Rightarrow> bool"

ML \<open>
val _ = check "a locale's assumption before the fixes of a constant's name: the constant"
  (Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>le\<close>) (Thm.prop_of @{thm le_l.le_l}));
\<close>

text \<open>The tables are cached by the theory data that they are computed from (6.3.1): a theory that
  imports another and one that adds nothing to it keeps the other's tables, and a theory keeps
  its tables while they are asked, newer theories coming (audit N8, N9).\<close>

concept 'a tc1 = tc1_op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes tc1_triv: "True"
concept 'a tc2 = tc2_op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes tc2_triv: "True"

ML \<open>
local
  fun child name parents f =
    Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));
  val tc1 = \<^const_name>\<open>tc1\<close>;
  val tc2 = \<^const_name>\<open>tc2\<close>;
  fun own c key =
    Concept_Notation.declare_own
      {concept = c, key = key, term = Concept_Notation.structure_of \<^theory> c};
  fun kept thy t = pointer_eq (Concept_Notation.table thy tc1, t);
in
  val _ =
    let
      val a = child "Table_Test_A" [\<^theory>] (own tc2 "probe");
      val b = child "Table_Test_B" [\<^theory>] I;
    in
      check "a diamond import keeps the tables"
        (kept (child "Table_Test_C" [a, b] I) (Concept_Notation.table a tc1))
    end;
  val _ =
    let
      val thy = own tc1 "probe0" \<^theory>;
      val t = Concept_Notation.table thy tc1;
      fun newer i =
        (ignore (Concept_Notation.table (own tc1 ("probe" ^ string_of_int i) thy) tc1);
         ignore (Concept_Notation.table thy tc1));
    in
      List.app newer (1 upto 16);
      check "the tables of a theory asked while newer ones come" (kept thy t)
    end;
end;
\<close>


section \<open>Constants that use the variables of a nested context (2.4)\<close>

text \<open>A constant defined in an unnamed context in a block, which uses variables that this context
  fixes.  The entry of the table is the constant that awaits them.  Where they are fixed, the bare
  name reads as Isabelle's abbreviation, the constant applied to them, and the entry is no
  candidate; elsewhere, and wherever the structure is written, the name is the entry.\<close>

concept 'a nmag = ncar :: "'a set" + nop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes nmag_triv: "True"

ML \<open>
(*s reads in ctxt as t does, up to eta-contraction, and prints there as p, which reads back where
  the variables of t have their types*)
fun reads_prints place ctxt s t p =
  let
    val label = place ^ ": " ^ quote s;
    fun same ctxt' s' = Envir.aeconv (Syntax.read_term ctxt' s', Syntax.read_term ctxt' t);
    val refused = message (fn () => Syntax.read_term ctxt s);
    val _ = check (label ^ " reads, got:\n" ^ the_default "" refused) (is_none refused);
    val _ = check (label ^ " reads as " ^ quote t) (same ctxt s);
    val q = printed ctxt s;
    val _ = check (label ^ " prints as " ^ quote p ^ ", got: " ^ quote q) (q = p);
  in
    check (label ^ ": what it prints as reads back")
      (same (Variable.declare_term (Syntax.read_term ctxt t) ctxt) p)
  end;

(*s is Isabelle's type error: its one reading does not fit*)
fun refused place ctxt s = type_clash ctxt (place ^ ": " ^ quote s ^ " is refused") s;

(*s, where the concept fact is marked in front of it, reads as t does after the fact unmarked*)
fun reads_marked place ctxt fact (s, t) =
  let
    val label = place ^ ", " ^ quote fact ^ " marked: " ^ quote s;
    fun marked () = Syntax.read_prop ctxt (fact ^ " \<lbrakk>structure\<rbrakk> \<Longrightarrow> " ^ s);
    val refused = message marked;
    val _ = check (label ^ " reads, got:\n" ^ the_default "" refused) (is_none refused);
  in
    check (label ^ " reads as " ^ quote t)
      (marked () aconv Syntax.read_prop ctxt (fact ^ " \<Longrightarrow> " ^ t))
  end;

(*the number of candidates of the bare name key, 0 where no structure gives it one*)
fun count_candidates ctxt key =
  (case AList.lookup (op =) (Concept_Notation.notations ctxt {names = true}) key of
    SOME cands => length cands
  | NONE => 0);
fun counts place ctxt expected =
  expected |> List.app (fn (key, n) =>
    let val m = count_candidates ctxt key in
      check (place ^ ": candidates of " ^ quote key ^ ", got: " ^ string_of_int m) (m = n)
    end);

(*the paragraph of 12.2 for the name key, of type 'a set where the variables are fixed, with the
  structure K of nmag marked at the position pos: the types do not say which is meant*)
fun ambiguous_with_K key pos =
  SOME (cat_lines
    ["Ambiguous name " ^ quote key,
     "Candidates:",
     "  nmag." ^ key ^ " K  : 'a set \<Rightarrow> 'a set    (from \"nmag K\"" ^ pos ^ ")",
     "  local." ^ key ^ "   : 'a set             (without a structure)",
     "Please annotate " ^ quote key ^ " with its type"]);

(*the names of the constants below in the block of nmag, where the variables are not those that the
  constants were defined with*)
fun outside place ctxt =
  let val outside = reads_prints place ctxt in
    outside "dH" "nmag.dH \<S>" "dH";
    outside "dH H" "nmag.dH \<S> H" "dH H";
    outside "x \<in> dH H" "x \<in> nmag.dH \<S> H" "x \<in> dH H";
    outside "cb H x y" "nmag.cb \<S> H x y" "cb H x y";
    outside "ge H x" "nmag.ge \<S> H x" "ge H x";
    (*the long name does not hold the structure, which would give x its type*)
    outside "nu H x" "nmag.nu H (x::'a)" "nu H x";
    outside "ab H" "nmag.ab \<S> H" "ab H";
    outside "hp H 0" "nmag.hp \<S> H 0" "hp H 0";
    outside "nn" "nmag.nn \<S>" "nn";
    outside "dHG H G" "nmag.dHG \<S> H G" "dHG H G";
    outside "dG G" "nmag.dG \<S> G" "dG G";
    outside "dO H" "nmag.dO \<S> H" "dO H";
    outside "dH\<^bsub>\<S>\<^esub> G" "nmag.dH \<S> G" "dH G";
    outside "dH\<^bsub>(K::'a nmag)\<^esub> H" "nmag.dH (K::'a nmag) H" "dH\<^bsub>K\<^esub> H";
    (*beside HOL's inv, as a name of the block: the type decides*)
    outside "inv (H::'a set) x" "nmag.inv \<S> H x" "inv H x";
    outside "inv (f::'a \<Rightarrow> 'a)" "Hilbert_Choice.inv (f::'a \<Rightarrow> 'a)" "Hilbert_Choice.inv f";
    refused place ctxt "dH \<union> H";
    counts place ctxt [("dH", 1), ("ge", 1), ("nn", 1), ("dHG", 1), ("inv", 2)]
  end;
\<close>

text \<open>A name of the block that is also an abbreviation of HOL: both stay candidates, as
  the abbreviation does not apply the entry.\<close>

context nmag
begin

definition range :: "'a set" where "range = ncar"

ML \<open>
val ctxt = \<^context>;
val _ = check "the entry and HOL's abbreviation: the type decides"
  (reads ctxt "(x::'a) \<in> range" "x \<in> nmag.range \<S>" andalso
   reads ctxt "range (f::nat \<Rightarrow> bool)" "Set.range (f::nat \<Rightarrow> bool)");
val _ = counts "the entry and HOL's abbreviation" ctxt [("range", 2)];
\<close>

end

context nmag
begin

context fixes H :: "'a set"
begin

definition dH :: "'a set" where "dH = H \<inter> ncar"
definition cb :: "'a \<Rightarrow> 'a \<Rightarrow> 'a set" where "cb x y = insert (nop x y) H"
abbreviation ab :: "'a set" where "ab \<equiv> H \<union> ncar"
fun hp :: "nat \<Rightarrow> 'a set" where
  "hp 0 = H"
| "hp (Suc n) = hp n \<inter> ncar"
inductive ge :: "'a \<Rightarrow> bool" where
  "x \<in> H \<Longrightarrow> ge x"
| "ge x \<Longrightarrow> ge y \<Longrightarrow> ge (nop x y)"

text \<open>One that uses H but not the structure of the block, one that uses no variable of the
  nested context, and one named like a constant of HOL.\<close>

definition nu :: "'a \<Rightarrow> 'a set" where "nu x = insert x H"
definition nn :: "'a set" where "nn = ncar"
definition inv :: "'a \<Rightarrow> 'a set" where "inv x = insert x (H \<inter> ncar)"

ML \<open>
val ctxt = \<^context>;
val inside = reads_prints "inside" ctxt;
val _ = inside "dH" "nmag.dH \<S> H" "dH";
val _ = inside "dH \<union> H" "nmag.dH \<S> H \<union> H" "dH \<union> H";
val _ = inside "x \<in> dH" "x \<in> nmag.dH \<S> H" "x \<in> dH";
val _ = inside "cb" "nmag.cb \<S> H" "cb";
(*operands without types*)
val _ = inside "cb x y" "nmag.cb \<S> H x y" "cb x y";
val _ = inside "ge x" "nmag.ge \<S> H x" "ge x";
val _ = inside "nu x" "nmag.nu H x" "nu x";
val _ = inside "ab" "nmag.ab \<S> H" "ab";
val _ = inside "ab \<union> H" "nmag.ab \<S> H \<union> H" "ab \<union> H";
val _ = inside "hp 0" "nmag.hp \<S> H 0" "hp 0";
val _ = inside "hp n \<union> H" "nmag.hp \<S> H n \<union> H" "hp n \<union> H";
(*an ordinary entry*)
val _ = inside "nn" "nmag.nn \<S>" "nn";
(*HOL's inv is hidden; the printer does not ask for the short name where two constants have it
  (names_unique)*)
val _ = inside "inv x" "nmag.inv \<S> H x" "local.inv x";
val _ = List.app (refused "inside" ctxt)
  ["dH H", "dH (G::'a set)", "cb H x y", "ge H x", "hp H 0", "ab H", "inv H x",
   "inv (f::'a \<Rightarrow> 'a)"];
val _ = counts "inside" ctxt
  [("dH", 0), ("cb", 0), ("ge", 0), ("nu", 0), ("ab", 0), ("hp", 0), ("nn", 1), ("inv", 0)];

(*with the structure written, that of the block or another: the entry*)
val _ = inside "dH\<^bsub>\<S>\<^esub> G" "nmag.dH \<S> G" "dH\<^bsub>\<S>\<^esub> G";
val _ = inside "dH\<^bsub>\<S>\<^esub>" "nmag.dH \<S>" "dH\<^bsub>\<S>\<^esub>";
val _ = inside "dH\<^bsub>\<S>\<^esub> H" "nmag.dH \<S> H" "dH";
val _ = inside "ge\<^bsub>\<S>\<^esub> G x" "nmag.ge \<S> G x" "ge\<^bsub>\<S>\<^esub> G x";
val _ = inside "dH\<^bsub>(K::'a nmag)\<^esub> H" "nmag.dH (K::'a nmag) H" "dH\<^bsub>K\<^esub> H";
\<close>

text \<open>Another structure of the concept marked: its entry is another meaning and stays a candidate.\<close>

ML \<open>
val ctxt = \<^context>;
val ([_], with_K) = Proof_Context.add_fixes [(\<^binding>\<open>K\<close>, SOME \<^typ>\<open>'a nmag\<close>, NoSyn)] ctxt;
val _ =
  [("x \<in> dH", "x \<in> nmag.dH \<S> H"), ("x \<in> dH H", "x \<in> nmag.dH K H"),
   ("cb x y = H", "nmag.cb \<S> H x y = H"), ("cb H x y = H", "nmag.cb K H x y = H"),
   ("x \<in> dH\<^bsub>\<S>\<^esub> G", "x \<in> nmag.dH \<S> G"), ("x \<in> dH\<^bsub>K\<^esub> G", "x \<in> nmag.dH K G"),
   (*an entry without the structure is one term on both structures: no other meaning*)
   ("P nu", "P (nmag.nu H)")]
  |> List.app (reads_marked "inside" with_K "nmag K");
val open_type =
  message (fn () => Syntax.read_prop with_K "nmag K \<lbrakk>structure\<rbrakk> \<Longrightarrow> P dH");
val _ = keep "a name of a nested context, another structure marked, its type open" open_type;
val _ = check ("inside, K marked, the type open, got:\n" ^ the_default "(none)" open_type)
  (open_type = ambiguous_with_K "dH" "");

(*a structure of another type: its entry, with or without the structure, is another meaning*)
val _ =
  [("y \<in> dH (B::'b set)", "y \<in> nmag.dH K (B::'b set)"),
   ("y \<in> nu (B::'b set) y", "y \<in> nmag.nu (B::'b set) y")]
  |> List.app (reads_marked "inside" ctxt "nmag (K::'b nmag)");

(*a variable without a type marked*)
val _ =
  [("x \<in> dH", "x \<in> nmag.dH \<S> H"), ("P nu", "P (nmag.nu H)")] |> List.app (fn (s, t) =>
    check ("inside, a variable without a type marked: " ^ quote s ^ " reads as " ^ quote t)
      (Term.aconv_untyped
        (Syntax.read_prop ctxt ("nmag U \<lbrakk>structure\<rbrakk> \<Longrightarrow> " ^ s),
         Syntax.read_prop ctxt ("nmag U \<Longrightarrow> " ^ t))));
(*it gives dH a candidate, which is closed over it as a copy, and nu none, so no copy*)
val under_U = Proof_Context.read_bracket [("U", SOME "'a nmag")] ctxt;
fun count_copies key =
  let
    val own: Concept_Notation.candidate =
      {term = #1 (Proof_Context.check_const {proper = true, strict = false} under_U (key, [])),
       source = NONE, concept = NONE, entry = NONE, from = K "", wrapped = NONE};
    val sources = Concept_Notation.sources under_U;
  in length (#2 (Concept_Notation.candidates under_U true [own] sources key)) end;
val _ = check "inside, a variable without a type marked: the copies"
  (count_copies "dH" = 1 andalso count_copies "nu" = 0);

(*the mark took effect after the definition, so K's entry comes first: what the nested context
  reads prints with its longer name (8.4 step 4)*)
val marked = Proof_Context.read_bracket [("K", SOME "'a nmag")] with_K;
val _ = counts "inside, K marked" marked [("dH", 2), ("nu", 0), ("nn", 1)];
fun prints_marked t p =
  let val q = printed marked t in
    check ("inside, K marked: " ^ quote t ^ " prints as " ^ quote p ^ ", got: " ^ quote q) (q = p);
    check ("inside, K marked: " ^ quote p ^ " reads back") (reads marked p t)
  end;
val _ = prints_marked "nmag.dH \<S> H" "local.dH";
val _ = prints_marked "nmag.dH K (G::'a set)" "dH G";
val _ = prints_marked "nmag.dH \<S> (G::'a set)" "dH\<^bsub>\<S>\<^esub> G";
\<close>

text \<open>A nested context in the nested one: constants that use the variables of both, of the inner
  one alone and of the outer one alone.\<close>

context fixes G :: "'a set"
begin

definition dHG :: "'a set" where "dHG = G \<inter> dH"
definition dG :: "'a set" where "dG = G \<inter> ncar"
definition dO :: "'a set" where "dO = H - ncar"

ML \<open>
val ctxt = \<^context>;
val inner = reads_prints "the inner context" ctxt;
val _ = inner "dHG" "nmag.dHG \<S> H G" "dHG";
val _ = inner "dG" "nmag.dG \<S> G" "dG";
val _ = inner "dO" "nmag.dO \<S> H" "dO";
val _ = inner "dH \<union> G" "nmag.dH \<S> H \<union> G" "dH \<union> G";
val _ = inner "ge x" "nmag.ge \<S> H x" "ge x";
val _ = List.app (refused "the inner context" ctxt) ["dHG G", "dHG H G", "dG G", "dO H", "dH H"];
val _ = counts "the inner context" ctxt [("dHG", 0), ("dG", 0), ("dO", 0), ("dH", 0)];
\<close>

end

ML \<open>
val ctxt = \<^context>;
val middle = reads_prints "after the inner end" ctxt;
(*the abbreviation awaits G: an abstraction over it*)
val _ = middle "dHG" "nmag.dHG \<S> H" "dHG";
val _ = middle "dHG G" "nmag.dHG \<S> H G" "dHG G";
val _ = middle "dO" "nmag.dO \<S> H" "dO";
(*G is fixed nowhere here: the entry*)
val _ = middle "dG" "nmag.dG \<S>" "dG";
val _ = middle "dG G" "nmag.dG \<S> G" "dG G";
val _ = List.app (refused "after the inner end" ctxt) ["dHG H G", "dO H"];
val _ = counts "after the inner end" ctxt [("dHG", 0), ("dO", 0), ("dG", 1)];
val _ = middle "dHG\<^bsub>\<S>\<^esub> G H" "nmag.dHG \<S> G H" "dHG\<^bsub>\<S>\<^esub> G H";
\<close>

text \<open>A variable whose type has a type variable that the type of the constant does not have.\<close>

context fixes f :: "'b \<Rightarrow> 'a"
begin

definition im :: "'a set" where "im = f ` UNIV \<inter> H \<inter> ncar"

ML \<open>val _ = reads_prints "where f is fixed" \<^context> "im" "nmag.im \<S> H f" "im"\<close>

end

ML \<open>
val ctxt = \<^context>;
(*the abbreviation is Isabelle's, the same in a locale: it takes that type as an argument first,
  im :: 'b itself \<Rightarrow> ('b \<Rightarrow> 'a) \<Rightarrow> 'a set, so it does not apply the entry, which stays*)
val _ = counts "where f is not fixed" ctxt [("im", 2)];
val _ = reads_prints "where f is not fixed" ctxt
  "im H (f::'b \<Rightarrow> 'a)" "nmag.im \<S> H (f::'b \<Rightarrow> 'a)" "im H f";
val _ = ["im", "im f"] |> List.app (fn s =>
  let val m = the_default "(none)" (message (fn () => Syntax.read_term ctxt s)) in
    check ("where f is not fixed: " ^ quote s ^ " is ambiguous, got:\n" ^ m)
      (String.isPrefix "Ambiguous name \"im\"" m)
  end);
\<close>

end

ML \<open>val _ = outside "the block after the end" \<^context>\<close>

end

context nmag
begin

ML \<open>val _ = outside "the block opened again" \<^context>\<close>

text \<open>A variable of the same name does not bring the applied reading back.\<close>

context fixes H :: "'a set"
begin
ML \<open>val _ = outside "another nested context" \<^context>\<close>
end

end

ML \<open>
val ctxt = \<^context>;
val _ = check "under a mark outside the block: the entry"
  (Syntax.read_prop ctxt "nmag (K::'a nmag) \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<in> dH H" aconv
    Syntax.read_prop ctxt "nmag (K::'a nmag) \<Longrightarrow> x \<in> nmag.dH K H");
val _ = check "a structure written outside the block: the entry"
  (reads ctxt "dH\<^bsub>(K::'a nmag)\<^esub> H" "nmag.dH (K::'a nmag) H");
\<close>

text \<open>A nested context in the block that declares the concept.\<close>

concept 'a nown = ocar :: "'a set" + assumes nown_triv: "True"
begin

context fixes H :: "'a set"
begin

definition oH :: "'a set" where "oH = H \<inter> ocar"

ML \<open>
val _ = reads_prints "inside, the block of the declaration" \<^context> "oH" "nown.oH \<S> H" "oH";
val _ = counts "inside, the block of the declaration" \<^context> [("oH", 0)];
\<close>

end

ML \<open>
val _ = reads_prints "the block of the declaration after the end" \<^context>
  "oH H" "nown.oH \<S> H" "oH H";
\<close>

end

text \<open>A structure marked by the nested context itself, before the definition: the name defined comes
  first (Marks_Test, step 6), so it prints short; the types decide as above.\<close>

context nmag
begin

context fixes K :: "'a nmag" (structure) and H :: "'a set"
begin

definition dK :: "'a set" where "dK = H \<inter> ncar\<^bsub>\<S>\<^esub>"

ML \<open>
val ctxt = \<^context>;
val _ = reads_prints "K marked by the nested context" ctxt
  "x \<in> dK" "x \<in> nmag.dK \<S> H" "x \<in> dK";
val _ = reads_prints "K marked by the nested context" ctxt "dK H" "nmag.dK K H" "dK H";
val _ = reads_prints "K marked by the nested context" ctxt
  "dK\<^bsub>\<S>\<^esub> G" "nmag.dK \<S> G" "dK\<^bsub>\<S>\<^esub> G";
val here =
  let val {block, outer, ...} = Proof_Context.marks_of ctxt
  in Protocol_Message.clean_output (Position.here (#pos (hd (block @ outer)))) end;
val open_type = message (fn () => Syntax.read_term ctxt "dK");
val _ = check ("K marked by the nested context, the type open, got:\n" ^ the_default "(none)" open_type)
  (open_type = ambiguous_with_K "dK" here);
\<close>

end

end

text \<open>The context of an instance, with the table of the instance.\<close>

concept_instance (in nmag) nsub: nmag
  where ncar = "H" (transparent)  nop = "nmag.nop \<S>" (transparent)
  for H :: "'a set"
  by -

context nmag.nsub
begin

context fixes A :: "'a set"
begin

definition iA :: "'a set" where "iA = A \<inter> ncar"

ML \<open>
val ctxt = \<^context>;
val inside = reads_prints "inside, an instance" ctxt;
val _ = inside "iA" "nmag.nsub.iA \<S> H A" "iA";
val _ = inside "iA \<union> A" "nmag.nsub.iA \<S> H A \<union> A" "iA \<union> A";
val _ = refused "inside, an instance" ctxt "iA A";
val _ = counts "inside, an instance" ctxt [("iA", 0)];
val _ = check "inside, an instance: the structure written"
  (reads ctxt "iA\<^bsub>nmag.nsub \<S> H\<^esub> B" "nmag.nsub.iA \<S> H B");
\<close>

end

ML \<open>
val outside = reads_prints "an instance context after the end" \<^context>;
val _ = outside "iA" "nmag.nsub.iA \<S> H" "iA";
val _ = outside "iA A" "nmag.nsub.iA \<S> H A" "iA A";
\<close>

end

text \<open>A name that the host's concept has at the type of the instance's entry: that entry hides the
  host's (5.2), in the nested context too, where it is no candidate itself.\<close>

concept 'a nhost = hcar :: "'a set" + assumes nhost_triv: "True"

context nhost
begin
definition hA :: "'a set \<Rightarrow> 'a set" where "hA B = B \<inter> hcar"
end

concept_instance (in nhost) hsub: nmag
  where ncar = "nhost.hcar \<S>" (transparent)  nop = "\<lambda>(x::'a) y. x" (transparent)
  by -

context nhost.hsub
begin

context fixes A :: "'a set"
begin

definition hA :: "'a set" where "hA = A \<inter> ncar"

ML \<open>
val ctxt = \<^context>;
val _ = reads_prints "inside, a name of the host" ctxt "hA" "nhost.hsub.hA \<S> A" "hA";
val _ = refused "inside, a name of the host" ctxt "hA A";
val _ = counts "inside, a name of the host" ctxt [("hA", 0)];
val _ = check "inside, a name of the host: its structure written"
  (reads ctxt "hA\<^bsub>\<S>\<^esub> A" "nhost.hA \<S> A");
\<close>

end

ML \<open>
val _ = reads_prints "after the end, a name of the host" \<^context>
  "hA A" "nhost.hsub.hA \<S> A" "hA A";
\<close>

end

text \<open>Other abbreviations named like an entry, under a mark.  An alias of the entry, which applies it
  to nothing more, leaves both candidates, in its context and, as an abstraction over the
  structure, in the theory afterwards.  One that applies the entry of the structure marked is as
  above, and leaves that of another structure.\<close>

context fixes K :: "'a nmag" (structure)
begin

abbreviation dH :: "'a set \<Rightarrow> 'a set" where "dH \<equiv> nmag.dH K"

ML \<open>
val ctxt = \<^context>;
val _ = counts "an alias of the entry" ctxt [("dH", 2)];
val _ = check "an alias of the entry" (reads ctxt "x \<in> dH A" "x \<in> nmag.dH K A");
\<close>

end

consts nmag0 :: "nat nmag"
consts nset0 :: "nat set"
abbreviation hp :: "nat \<Rightarrow> nat set" where "hp \<equiv> nmag.hp nmag0 nset0"

ML \<open>
fun marked s = Proof_Context.read_bracket [(s, SOME "nat nmag")] \<^context>;
val _ = counts "abbreviations of the theory" (marked "nmag0") [("dH", 2), ("hp", 0)];
val _ = check "an abbreviation that applies the entry"
  (reads (marked "nmag0") "hp 0" "nmag.hp nmag0 nset0 0");
val _ = refused "an abbreviation that applies the entry" (marked "nmag0") "hp nset0 0";
val _ = counts "abbreviations of the theory, another structure marked" (marked "L") [("hp", 2)];
\<close>

text \<open>A polymorphic structure, marked at the type of the abbreviation and at another.\<close>

consts nmag1 :: "'a nmag"
abbreviation ge :: "nat \<Rightarrow> bool" where "ge \<equiv> nmag.ge nmag1 nset0"

ML \<open>
val _ = reads_marked "a polymorphic structure" \<^context> "nmag (nmag1::nat nmag)"
  ("ge z", "nmag.ge nmag1 nset0 z");
val _ = reads_marked "a polymorphic structure" \<^context> "nmag (nmag1::bool nmag)"
  ("ge (C::bool set) z", "nmag.ge nmag1 (C::bool set) z");
\<close>

text \<open>Between the ends of two nested contexts, where none of the variables is fixed: the name is the
  entry alone, also on a structure that the outer context marks.\<close>

context nmag
begin

context
begin

context
  fixes H :: "'a set"
begin
definition oH :: "'a \<Rightarrow> 'a set" where "oH x = insert (nop x x) H"
end

ML \<open>
val ctxt = \<^context>;
val _ = reads_prints "an outer nested context" ctxt "oH G x" "nmag.oH \<S> G x" "oH G x";
val _ = counts "an outer nested context" ctxt [("oH", 1)];
\<close>

end

context
  fixes K :: "'a nmag"
  assumes "nmag K \<lbrakk>structure\<rbrakk>"
begin

context
  fixes H :: "'a set"
begin
definition kH :: "'a \<Rightarrow> 'a set" where "kH x = insert (nop\<^bsub>\<S>\<^esub> x x) H"
definition k0 :: "'a \<Rightarrow> 'a" where "k0 x = nop\<^bsub>\<S>\<^esub> x x"
end

ML \<open>
val outer = reads_prints "an outer nested context that marks K" \<^context>;
val _ = outer "kH G x" "nmag.kH K G x" "kH G x";
val _ = outer "k0 x" "nmag.k0 K x" "k0 x";
val _ = outer "kH\<^bsub>\<S>\<^esub> G x" "nmag.kH \<S> G x" "kH\<^bsub>\<S>\<^esub> G x";
\<close>

end

end

end
