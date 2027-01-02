theory Template_Test
  imports Concept.Concept
begin

text \<open>Templates, triggers and name keys (notation plan 6.1, 6.12 (3) to (5), 6.4 "名字的带下标写法").
  Only parsing: nothing resolves a trigger yet.  Every failed check fails the build.\<close>

ML \<open>
fun check name b = if b then () else error ("Template_Test: failed: " ^ name);

fun register name typ mx thy =
  #2 (Concept_Notation.register_template (Proof_Context.init_global thy)
    {name = name, typ = typ, mixfix = mx} thy);

fun registered name typ mx thy =
  #1 (Concept_Notation.register_template (Proof_Context.init_global thy)
    {name = name, typ = typ, mixfix = mx} thy);

val binT = \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>;
fun infixl_ s p = Infixl (Input.string s, p, Position.no_range);
fun infixr_ s p = Infixr (Input.string s, p, Position.no_range);
fun infix_ s p = Infix (Input.string s, p, Position.no_range);

(*a parsed term without its type constraints: those of positions among them*)
fun strip_constraints (Const ("_type_constraint_", _) $ t) = strip_constraints t
  | strip_constraints (t $ u) = strip_constraints t $ strip_constraints u
  | strip_constraints (Abs (x, T, t)) = Abs (x, T, strip_constraints t)
  | strip_constraints t = t;

fun parse ctxt (src: Input.source) =
  Syntax.parse_term ctxt (Syntax.implode_input src) |> strip_constraints;

(*the trigger at the head of a term: its key, its body, its arguments*)
fun dest t =
  (case strip_comb t of
    (h, a :: args) =>
      Option.map (fn (key, body) => (key, body, args)) (Concept_Notation.dest_trigger (h $ a))
  | _ => NONE);

(*the message of the error that f raises: a failed parse wraps its errors in Exn.EXCEPTIONS*)
fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));
\<close>


section \<open>Key names\<close>

ML \<open>
local open Concept_Notation in

val _ = check "infix *" (key_name [Term_Slot, Delimiter "*", Term_Slot] = "_infix_star");
val _ = check "infix +" (key_name [Term_Slot, Delimiter "+", Term_Slot] = "_infix_plus");
val _ = check "prefix -" (key_name [Delimiter "-", Term_Slot] = "_prefix_minus");
val _ = check "postfix" (key_name [Term_Slot, Delimiter "!", Term_Slot] <> key_name [Term_Slot, Delimiter "!"]);
val _ = check "constant" (key_name [Delimiter "\<one>"] = "_const_one");
val _ = check "a symbol" (key_name [Term_Slot, Delimiter "\<otimes>", Term_Slot] = "_infix_otimes");
val _ = check "binder"
  (key_name [Delimiter "\<Otimes>", Binder_Slot, Delimiter ".", Term_Slot] = "_binder_Otimes");
val _ = check "mixfix"
  (key_name [Term_Slot, Delimiter "[", Term_Slot, Delimiter ":=", Term_Slot, Delimiter "]"] =
    "_mixfix_X_lbrack_X_coloneq_X_rbrack");

(*injective*)
val _ = check "one delimiter ** and two delimiters *"
  (key_name [Delimiter "**"] <> key_name [Delimiter "*", Delimiter "*"]);
val _ = check "a symbol named like a word of an operator"
  (key_name [Delimiter "\<star>"] <> key_name [Delimiter "*"]);
val _ = check "an ASCII word and a symbol of that name"
  (key_name [Delimiter "in"] <> key_name [Delimiter "\<in>"]);
val _ = check "a binder and a mixfix of the same delimiters"
  (key_name [Delimiter "\<Otimes>", Binder_Slot, Delimiter ".", Term_Slot] <>
    key_name [Delimiter "\<Otimes>", Term_Slot, Delimiter ".", Term_Slot]);
val _ = check "a slot and a delimiter X"
  (key_name [Delimiter "X", Term_Slot, Delimiter "a"] <> key_name [Term_Slot, Term_Slot, Delimiter "a"]);

(*as messages quote a notation*)
val _ = check "written: infix" (written [Term_Slot, Delimiter "\<otimes>", Term_Slot] = "\<otimes>");
val _ = check "written: mixfix"
  (written [Delimiter "[", Term_Slot, Delimiter ",", Term_Slot, Delimiter "]"] = "[_, _]");

end;
\<close>


section \<open>Templates of new symbols\<close>

setup \<open>
  register "mult" binT (infixl_ "\<otimes>" 70)
  #> register "one" \<^typ>\<open>'a\<close> (Mixfix.mixfix "\<one>")
  #> register "big" \<^typ>\<open>('a \<Rightarrow> 'b) \<Rightarrow> 'b\<close> (Binder (Input.string "\<Otimes>", 10, 10, Position.no_range))
  #> register "upd" \<^typ>\<open>'a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'a\<close>
      (Mixfix (Input.string "_ upd _ to _", [1000, 0, 0], 900, Position.no_range))
\<close>

ML \<open>
val ctxt = \<^context>;
val thy = \<^theory>;

val _ = check "the key is registered" (Concept_Notation.is_template thy "_infix_otimes");
val _ = check "no original constant"
  (null (#originals (the (Concept_Notation.registration thy "_infix_otimes"))));

val _ = check "x \<otimes> y"
  (case dest (parse ctxt \<open>x \<otimes> y\<close>) of
    SOME ("_infix_otimes", Bound 0, [Free ("x", _), Free ("y", _)]) => true | _ => false);
val _ = check "x \<otimes>\<^bsub>R\<^esub> y"
  (case dest (parse ctxt \<open>x \<otimes>\<^bsub>R\<^esub> y\<close>) of
    SOME ("_infix_otimes", Free ("R", _), [Free ("x", _), Free ("y", _)]) => true | _ => false);
val _ = check "the section"
  (case dest (parse ctxt \<open>(\<otimes>)\<close>) of SOME ("_infix_otimes", Bound 0, []) => true | _ => false);
val _ = check "the section with a structure"
  (case dest (parse ctxt \<open>(\<otimes>\<^bsub>R\<^esub>)\<close>) of
    SOME ("_infix_otimes", Free ("R", _), []) => true | _ => false);
val _ = check "the section as an argument"
  (case parse ctxt \<open>f (\<otimes>) x\<close> of
    Free ("f", _) $ t $ Free ("x", _) => is_some (dest t) | _ => false);
val _ = check "infixl associates to the left"
  (case dest (parse ctxt \<open>a \<otimes> b \<otimes> c\<close>) of
    SOME (_, _, [t, Free ("c", _)]) => is_some (dest t) | _ => false);
val _ = check "the priority 70 against + of 65"
  (case parse ctxt \<open>a + b \<otimes> c\<close> of
    Const (\<^const_name>\<open>plus\<close>, _) $ Free ("a", _) $ t => is_some (dest t) | _ => false);

val _ = check "no argument"
  (case dest (parse ctxt \<open>\<one>\<close>) of SOME ("_const_one", Bound 0, []) => true | _ => false);
val _ = check "no argument, with a structure"
  (case dest (parse ctxt \<open>\<one>\<^bsub>R\<^esub>\<close>) of
    SOME ("_const_one", Free ("R", _), []) => true | _ => false);
val _ = check "a structure that is a compound term"
  (case dest (parse ctxt \<open>x \<otimes>\<^bsub>f R (\<one>\<^bsub>S\<^esub>)\<^esub> y\<close>) of
    SOME ("_infix_otimes", Free ("f", _) $ Free ("R", _) $ t, [_, _]) =>
      (case dest t of SOME ("_const_one", Free ("S", _), []) => true | _ => false)
  | _ => false);

(*a bound structure is under the abstraction of the trigger: its index is one more*)
val _ = check "a bound structure"
  (case parse ctxt \<open>\<lambda>R. x \<otimes>\<^bsub>R\<^esub> y\<close> of
    Abs ("R", _, t) =>
      (case dest t of SOME ("_infix_otimes", Bound 1, [_, _]) => true | _ => false)
  | _ => false);
val _ = check "a bound operand"
  (case parse ctxt \<open>\<lambda>x. x \<otimes> y\<close> of
    Abs ("x", _, t) =>
      (case dest t of SOME ("_infix_otimes", Bound 0, [Bound 0, Free ("y", _)]) => true | _ => false)
  | _ => false);

(*a binder: one layer for each variable*)
val _ = check "binder"
  (case dest (parse ctxt \<open>\<Otimes>x y. f x y\<close>) of
    SOME ("_binder_Otimes", Bound 0, [Abs ("x", _, t)]) =>
      (case dest t of
        SOME ("_binder_Otimes", Bound 0, [Abs ("y", _, Free ("f", _) $ Bound 1 $ Bound 0)]) => true
      | _ => false)
  | _ => false);
(*printing a binder's trigger, as a placeholder prints in a message: not through the filling of
  operands taken by eta-contraction (P1.3), which a binder does not have*)
val binder_trigger = parse ctxt \<open>\<Otimes>x y. f x y\<close>;
val binder_printed =
  Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term ctxt) binder_trigger);
val _ = check ("a binder's trigger prints as binder notation: " ^ quote binder_printed)
  (String.isPrefix "\<Otimes>" binder_printed);
val _ = check "a binder's printed trigger parses again"
  (case dest (parse ctxt (Input.string binder_printed)) of
    SOME ("_binder_Otimes", Bound 0, [Abs (_, _, t)]) =>
      (case dest t of
        SOME ("_binder_Otimes", Bound 0, [Abs (_, _, Free ("f", _) $ Bound 1 $ Bound 0)]) => true
      | _ => false)
  | _ => false);
val _ = check "binder with a structure"
  (case dest (parse ctxt \<open>\<Otimes>\<^bsub>R\<^esub>x. f x\<close>) of
    SOME ("_binder_Otimes", Free ("R", _), [Abs ("x", _, _)]) => true | _ => false);
(*every layer has the structure as written, out of the abstractions: an outer variable of its
  name does not capture it in the inner layers (2.1)*)
val _ = check "binder with a structure, two variables"
  (case dest (parse ctxt \<open>\<Otimes>\<^bsub>R\<^esub>x y. f x y\<close>) of
    SOME ("_binder_Otimes", Free ("R", _), [Abs ("x", _, t)]) =>
      (case dest t of
        SOME ("_binder_Otimes", Free ("R", _), [Abs ("y", _, _)]) => true
      | _ => false)
  | _ => false);
val _ = check "binder with a structure named like its first variable"
  (case dest (parse ctxt \<open>\<Otimes>\<^bsub>y\<^esub>y x. f y x\<close>) of
    SOME ("_binder_Otimes", Free ("y", _), [Abs ("y", _, t)]) =>
      (case dest t of
        SOME ("_binder_Otimes", Free ("y", _), [Abs ("x", _, _)]) => true
      | _ => false)
  | _ => false);

(*a mixfix: the index comes after the first delimiter*)
val _ = check "mixfix"
  (case dest (parse ctxt \<open>m upd a to b\<close>) of
    SOME (_, Bound 0, [Free ("m", _), Free ("a", _), Free ("b", _)]) => true | _ => false);
val _ = check "mixfix with a structure"
  (case dest (parse ctxt \<open>m upd\<^bsub>R\<^esub> a to b\<close>) of
    SOME (_, Free ("R", _), [Free ("m", _), Free ("a", _), Free ("b", _)]) => true | _ => false);
\<close>

text \<open>The same template again leaves the grammar as it is; another annotation on the key is
  read with the template in force, and the caller sees that the priorities differ.\<close>

ML \<open>
val thy = \<^theory>;
val _ = check "the same template again"
  (Syntax.eq_syntax (Sign.syntax_of thy,
    Sign.syntax_of (register "mult2" binT (infixl_ "\<otimes>" 70) thy)));
val _ = check "another annotation on the key"
  (Syntax.eq_syntax (Sign.syntax_of thy,
    Sign.syntax_of (register "meet" binT (infixr_ "\<otimes>" 65) thy)));
val {key, own, in_force} = registered "meet" binT (infixr_ "\<otimes>" 65) thy;
val _ = check "its key" (key = "_infix_otimes");
val _ = check "its own priorities" (#priorities own = [66, 65] andalso #priority own = 65);
val _ = check "the priorities in force"
  (#priorities (#template in_force) = [70, 71] andalso #priority (#template in_force) = 70);
val _ = check "the template in force is an annotation's"
  (#owner in_force = Concept_Notation.Of_Annotation);
\<close>

text \<open>A template has the symbols of its annotation, not its text, which is made where a symbol is
  declared and where a message quotes the annotation.\<close>

ML \<open>
fun own_template text =
  #own (registered "diam" binT (Mixfix (Input.string text, [60, 61], 60, Position.no_range)) thy);
val _ = check "two spellings of one layout are one template"
  (own_template "(2_ \<diamondop>/ _)" = own_template "(\<open>indent=2\<close>_ \<diamondop>/ _)");
val _ = check "another layout is another template"
  (own_template "(2_ \<diamondop>/ _)" <> own_template "(_ \<diamondop>/ _)");

(*every production of a logical constant in Main: the text of its symbols is read as them*)
fun symbols (Syntax_Ext.XProd (_, xsymbs, _, _)) =
  xsymbs |> map
    (fn Syntax_Ext.Argument (s, p) => Syntax_Ext.Argument (if s = "index" then s else "", p)
      | xsymb => xsymb);
fun text_of (Syntax_Ext.XProd (_, xsymbs, _, _)) =
  Concept_Notation.template_text "\<index>" xsymbs;
fun read_back (xprod as Syntax_Ext.XProd (_, xsymbs, _, p)) =
  let
    val ps = xsymbs |> map_filter
      (fn Syntax_Ext.Argument (s, p) => if s = "index" then NONE else SOME p | _ => NONE);
    val mx = Mixfix (Input.string (text_of xprod), ps, p, Position.no_range);
    val decl = (Lexicon.mark_const "c", Mixfix.default_constraint \<^context> mx, mx);
    val Syntax_Ext.Syn_Ext {xprods, ...} = Mixfix.syn_ext_consts \<^context> [] [decl];
  in map symbols xprods = [symbols xprod] end;
val constants_of_main =
  Sign.syntax_of (Context.get_theory {long = false} thy "Main")
  |> Syntax.get_xprods (fn Syntax_Ext.XProd (_, _, c, _) =>
      Lexicon.is_const (perhaps (try (unprefix (Lexicon.mark_indexed ""))) c));
val wrong = filter_out (fn xprod => the_default false (try read_back xprod)) constants_of_main;
val _ = check ("the texts read as other symbols: " ^ commas_quote (map text_of wrong))
  (not (null constants_of_main) andalso null wrong);
\<close>

text \<open>The right-hand side of a rule has no positions: the translation still gets its arguments
  right.\<close>

syntax "_twice" :: "logic \<Rightarrow> logic"  (\<open>TWICE _\<close> [100] 100)
translations "TWICE x" \<rightharpoonup> "x \<otimes> x"

ML \<open>
val _ = check "a rule with a template symbol"
  (case dest (parse \<^context> \<open>TWICE a\<close>) of
    SOME ("_infix_otimes", Bound 0, [Free ("a", _), Free ("a", _)]) => true | _ => false);
\<close>


section \<open>Displacing the notation of constants\<close>

ML \<open>
val thy = \<^theory>;
(*the original constants of a registration, each with the number of its productions that were in
  the grammar before and are gone after*)
fun originals_of mx typ =
  let
    val ({in_force, ...}, thy') =
      Concept_Notation.register_template (Proof_Context.init_global thy)
        {name = "c", typ = typ, mixfix = mx} thy;
    fun count thy c =
      length (Syntax.get_xprods (fn Syntax_Ext.XProd (_, _, t, _) => t = Lexicon.mark_const c)
        (Sign.syntax_of thy));
  in map (fn c => (c, count thy c - count thy' c)) (#originals in_force) end;

val _ = check "+" (originals_of (infixl_ "+" 65) binT = [(\<^const_name>\<open>plus\<close>, 2)]);
val _ = check "*" (originals_of (infixl_ "*" 70) binT = [(\<^const_name>\<open>times\<close>, 2)]);
val _ = check "infix -" (originals_of (infixl_ "-" 65) binT = [(\<^const_name>\<open>minus\<close>, 2)]);
val _ = check "prefix -"
  (originals_of (Mixfix (Input.string "- _", [81], 80, Position.no_range)) \<^typ>\<open>'a \<Rightarrow> 'a\<close> =
    [(\<^const_name>\<open>uminus\<close>, 1)]);
(*the sections of these are declarations of their own*)
val _ = check "\<le>" (originals_of (infix_ "\<le>" 50) \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> bool\<close> = [(\<^const_name>\<open>less_eq\<close>, 2)]);
val _ = check "<" (originals_of (infix_ "<" 50) \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> bool\<close> = [(\<^const_name>\<open>less\<close>, 2)]);
val _ = check "\<in>"
  (originals_of (infix_ "\<in>" 50) \<^typ>\<open>'a \<Rightarrow> 'a set \<Rightarrow> bool\<close> = [(\<^const_name>\<open>Set.member\<close>, 2)]);
val _ = check "if then else"
  (originals_of (Mixfix (Input.string "if _ then _ else _", [0, 0, 10], 10, Position.no_range))
    \<^typ>\<open>bool \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close> = [(\<^const_name>\<open>If\<close>, 1)]);

(*the displaced notation counts as registered first*)
val {own, in_force, ...} = registered "le" \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> bool\<close> (infixl_ "\<le>" 55) thy;
val _ = check "the priorities of the displaced notation stay"
  (#priorities (#template in_force) = [51, 51] andalso #priority (#template in_force) = 50
    andalso #priorities own = [55, 56]);
val _ = check "the owner is the displaced constant"
  (#owner in_force = Concept_Notation.Of_Constant \<^const_name>\<open>less_eq\<close>);

(*Pure's notation and syntax constants are refused*)
val _ = check "_ is reserved"
  (message (fn () => registered "c" \<^typ>\<open>'a\<close> (Mixfix.mixfix "'_") thy) =
    SOME "Notation \"'_\" is reserved and cannot be used for user constants");
val _ = check "a binder of Isabelle is reserved"
  (message (fn () => registered "c" \<^typ>\<open>('a \<Rightarrow> bool) \<Rightarrow> bool\<close>
      (Binder (Input.string "\<forall>", 10, 10, Position.no_range)) thy) =
    SOME "Notation \"\<forall> _. _\" is reserved and cannot be used for user constants");
(*and so is the notation of a constant on propositions of Pure
  (2.3 of ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md)*)
val _ = check "=simp=> is reserved"
  (message (fn () =>
      registered "c" \<^typ>\<open>bool \<Rightarrow> bool \<Rightarrow> bool\<close> (infixr_ "=simp=>" 1) thy) =
    SOME "Notation \"=simp=>\" is reserved and cannot be used for user constants");
\<close>

setup \<open>register "mult" binT (infixl_ "*" 70) #> register "sub" binT (infixl_ "-" 65)\<close>

ML \<open>
val ctxt = \<^context>;
val _ = check "x * y is a trigger"
  (case dest (parse ctxt \<open>x * y\<close>) of
    SOME ("_infix_star", Bound 0, [Free ("x", _), Free ("y", _)]) => true | _ => false);
val _ = check "(*) is a trigger"
  (case dest (parse ctxt \<open>(*)\<close>) of SOME ("_infix_star", Bound 0, []) => true | _ => false);
val _ = check "foldr (*) xs z"
  (case parse ctxt \<open>foldr (*) xs z\<close> of
    Const (\<^const_name>\<open>foldr\<close>, _) $ t $ _ $ _ => is_some (dest t) | _ => false);
val _ = check "the priorities of * stay"
  (case parse ctxt \<open>a + b * c\<close> of
    Const (\<^const_name>\<open>plus\<close>, _) $ Free ("a", _) $ t => is_some (dest t) | _ => false);
(*the displaced constant reads back from its original symbol*)
val _ = check "times is printed with the symbol"
  (Protocol_Message.clean_output
    (Print_Mode.setmp [] (Syntax.string_of_term ctxt)
      (Const (\<^const_name>\<open>times\<close>, \<^typ>\<open>nat \<Rightarrow> nat \<Rightarrow> nat\<close>) $ Free ("m", \<^typ>\<open>nat\<close>) $ Free ("n", \<^typ>\<open>nat\<close>)))
    = "m * n");

(*an infix - makes no keyword of "(-"*)
val _ = check "x - y is a trigger"
  (case dest (parse ctxt \<open>x - y\<close>) of SOME ("_infix_minus", Bound 0, [_, _]) => true | _ => false);
val _ = check "(- x)"
  (case parse ctxt \<open>(- x)\<close> of Const (\<^const_name>\<open>uminus\<close>, _) $ Free ("x", _) => true | _ => false);
val _ = check "(-1)" (can (parse ctxt) \<open>(-1)\<close>);
val _ = check "(-)"
  (case dest (parse ctxt \<open>(-)\<close>) of SOME ("_infix_minus", Bound 0, []) => true | _ => false);
\<close>


section \<open>Names\<close>

setup \<open>fold Concept_Notation.add_name_key ["carrier", "inv", "sub", "norm"]\<close>

ML \<open>
val ctxt = \<^context>;

(*a name Isabelle reads as a free variable: the trigger carries it (2.2); inv is a constant of
  Isabelle (Hilbert_Choice.inv), which is asked for where the trigger is resolved*)
val _ = check "a bare name"
  (case dest (parse ctxt \<open>carrier\<close>) of
    SOME ("carrier", Bound 0 $ Free ("carrier", _), []) => true | _ => false);
val _ = check "a name applied"
  (case dest (parse ctxt \<open>inv x\<close>) of SOME ("inv", Bound 0, [Free ("x", _)]) => true | _ => false);
val _ = check "a name with a structure"
  (case dest (parse ctxt \<open>carrier\<^bsub>G\<^esub>\<close>) of SOME ("carrier", Free ("G", _), []) => true | _ => false);
val _ = check "x \<in> carrier\<^bsub>G\<^esub>"
  (case parse ctxt \<open>x \<in> carrier\<^bsub>G\<^esub>\<close> of
    Const (\<^const_name>\<open>Set.member\<close>, _) $ Free ("x", _) $ t =>
      (case dest t of SOME ("carrier", Free ("G", _), []) => true | _ => false)
  | _ => false);
val _ = check "inv\<^bsub>K\<^esub> (inv\<^bsub>K\<^esub> x) = x"
  (case parse ctxt \<open>inv\<^bsub>K\<^esub> (inv\<^bsub>K\<^esub> x) = x\<close> of
    Const (\<^const_name>\<open>HOL.eq\<close>, _) $ t $ Free ("x", _) =>
      (case dest t of
        SOME ("inv", Free ("K", _), [u]) =>
          (case dest u of SOME ("inv", Free ("K", _), [Free ("x", _)]) => true | _ => false)
      | _ => false)
  | _ => false);
val _ = check "sub\<^bsub>G\<^esub> H"
  (case dest (parse ctxt \<open>sub\<^bsub>G\<^esub> H\<close>) of
    SOME ("sub", Free ("G", _), [Free ("H", _)]) => true | _ => false);
val _ = check "carrier\<^bsub>sub\<^bsub>G\<^esub> H\<^esub>"
  (case dest (parse ctxt \<open>carrier\<^bsub>sub\<^bsub>G\<^esub> H\<^esub>\<close>) of
    SOME ("carrier", t, []) =>
      (case dest t of SOME ("sub", Free ("G", _), [Free ("H", _)]) => true | _ => false)
  | _ => false);
val _ = check "a bound structure of a name"
  (case parse ctxt \<open>\<lambda>K. carrier\<^bsub>K\<^esub>\<close> of
    Abs ("K", _, t) => (case dest t of SOME ("carrier", Bound 1, []) => true | _ => false)
  | _ => false);

val _ = check "subscripts of identifiers are as before"
  (case parse ctxt \<open>x\<^sub>1 + y\<^sub>2\<close> of
    Const (\<^const_name>\<open>plus\<close>, _) $ Free ("x\<^sub>1", _) $ Free ("y\<^sub>2", _) => true | _ => false);
val _ = check "(f x)\<^bsub>G\<^esub> is no syntax" (not (can (parse ctxt) \<open>(f x)\<^bsub>G\<^esub>\<close>));

(*the identifier before a structure must be a name of some concept*)
val _ =
  (case message (fn () => parse ctxt \<open>f\<^bsub>G\<^esub>\<close>) of
    SOME msg =>
      check "f\<^bsub>G\<^esub>"
        (String.isPrefix "The name \"f\"" msg andalso
          String.isSuffix (" cannot be written with a structure \"G\": " ^
            "no concept has a component, definition or instance named \"f\"") msg)
  | NONE => error "Template_Test: failed: f\<^bsub>G\<^esub> is refused");

(*variables and qualified names are as before*)
val (_, ctxt') = Variable.add_fixes ["norm"] ctxt;
val _ = check "a fixed variable stays a variable"
  (case parse ctxt' \<open>norm x\<close> of Free ("norm", _) $ Free ("x", _) => true | _ => false);
val _ = check "a bound variable"
  (case parse ctxt \<open>\<lambda>carrier. carrier\<close> of Abs ("carrier", _, Bound 0) => true | _ => false);
val _ = check "a qualified name is the constant"
  (case parse ctxt \<open>Hilbert_Choice.inv f\<close> of
    Const ("Hilbert_Choice.inv", _) $ Free ("f", _) => true | _ => false);
val _ = check "another name is as before"
  (case parse ctxt \<open>id x\<close> of Const (\<^const_name>\<open>id\<close>, _) $ Free ("x", _) => true | _ => false);
\<close>

end
