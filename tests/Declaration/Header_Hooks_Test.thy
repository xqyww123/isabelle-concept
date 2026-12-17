(*the hooks of the header steps (ai-artifacts/concept_D_header_steps_interface_2026-12-13.md):
  what the declaration hands to Header_Symbols, Where_Reading, Header_Reading and Header_Checked,
  and in which order.  The hooks here record their arguments, and the state of Header_Reading,
  to Header_Hooks_Test.out and return their state unchanged; a last Header_Reading hands back
  another proposition, which the declaration checks and Header_Checked is given*)
theory Header_Hooks_Test
  imports Concept.Concept
begin

ML \<open>
structure HH =
struct

(*the lines that the hooks wrote, the latest first*)
val lines = Unsynchronized.ref ([]: string list);
fun say ss = lines := rev ss @ ! lines;

fun clean pretty = Protocol_Message.clean_output (Pretty.unformatted_string_of pretty);

(*a parsed term without its type constraints, those of positions among them, in Isabelle's own
  printing: the uncheck phases of packages expect a checked term*)
fun show_term ctxt t =
  clean (Syntax.unparse_term ctxt
    (singleton (Proof_Context.standard_term_uncheck ctxt) (Type.strip_constraints t)));

fun show_props ctxt props = space_implode " | " (map (show_term ctxt) props);

(*one line per clause, as each is shown*)
fun show_clauses shown =
  shown |> map_index (fn (i, s) => "  clause " ^ string_of_int (i + 1) ^ ": " ^ s);

fun header_symbols {concept, fields, qualifiers} thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val shown = if null qualifiers then "none" else commas (map Binding.name_of qualifiers);
  in
    say (("Header_Symbols " ^ concept) :: map (fn (b, T, mx) =>
      "  " ^ Binding.name_of b ^ " :: " ^ clean (Syntax.pretty_typ ctxt T) ^
        (if Mixfix.is_empty mx then "" else " " ^ clean (Mixfix.pretty_mixfix mx))) fields @
      ["  qualifiers: " ^ shown]);
    thy
  end;

fun where_reading {concept, assumptions, views} ctxt =
  let
    val shown =
      if null views then "none" else commas (map (fn (x, c) => x ^ " of " ^ c) views);
  in
    say (("Where_Reading " ^ concept) :: ("  views: " ^ shown) ::
      show_clauses (map (show_props ctxt) assumptions));
    ctxt
  end;

(*each assumption by its name, with its propositions*)
fun header_reading {concept} (ctxt, assumptions) =
  (say (("Header_Reading " ^ concept) ::
      show_clauses
        (assumptions |> map (fn asms =>
          space_implode "; "
            (map (fn (a, props) => Binding.name_of a ^ ": " ^ show_props ctxt props) asms))));
    (ctxt, assumptions));

(*set on the context that a Header_Reading hook hands back*)
structure Mark = Proof_Data(type T = bool fun init _ = false);

(*each assumption by its name, with its propositions as checked*)
fun header_checked {context = ctxt, concept, S, assumptions} () =
  say (("Header_Checked " ^ concept ^ " over " ^ Term.term_name S) ::
    map (fn (a, props) => "  " ^ Binding.name_of a ^ ": " ^ show_props ctxt props) assumptions);

end
\<close>

setup \<open>
  Context.theory_map
   (Concept_Package.Header_Symbols.add 0 HH.header_symbols #>
    Concept_Type.Where_Reading.add 0 HH.where_reading #>
    Concept_Package.Header_Reading.add 0 HH.header_reading #>
    Concept_Package.Header_Checked.add 0 HH.header_checked)
\<close>


section \<open>Three headers\<close>

text \<open>a field without mixfix, no assumption\<close>

concept 'a hh_rel = le :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

text \<open>a field with mixfix, which is handed over; one clause\<close>

concept 'a hh_magma = elems :: "'a set" + mul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<odot>\<close> 70)
  + assumes closed: "x \<in> elems \<Longrightarrow> y \<in> elems \<Longrightarrow> mul x y \<in> elems"

text \<open>a parent; three views with a qualifier: the second has no where clause, so Where_Reading is
  not invoked for it, and the where of the third uses the first; two clauses, the second with a
  for\<close>

concept 'a hh_loop = "'a hh_magma" + unit :: 'a (\<open>\<one>\<close>) + twin :: "'a \<Rightarrow> 'a"
  + below: "'a hh_rel" where le = "\<lambda>x y. mul x y = y"
  + side: "'a hh_rel"
  + above: "'a hh_rel" where le = "\<lambda>x y. hh_rel.le below y x"
  + assumes unit_in: "unit \<in> elems"
  + assumes left: "mul unit x = x" and right: "mul x unit = x" for x

ML \<open>
  val heard = rev (! HH.lines);
  val _ =
    File.write
      (Path.append (Resources.master_directory \<^theory>) (Path.basic "Header_Hooks_Test.out"))
      (cat_lines heard ^ "\n");
  (*the hooks in their order, the qualifiers, the views that each where sees, the number of
    clauses*)
  fun shape s =
    if String.isPrefix "  clause " s then Option.map #1 (first_field ":" s)
    else if String.isPrefix "  views:" s orelse String.isPrefix "  qualifiers:" s orelse
      not (String.isPrefix " " s) then SOME s
    else NONE;
  val _ =
    \<^assert> (map_filter shape heard =
      ["Header_Symbols Header_Hooks_Test.hh_rel",
       "  qualifiers: none",
       "Header_Reading Header_Hooks_Test.hh_rel",
       "Header_Checked Header_Hooks_Test.hh_rel over \<S>",
       "Header_Symbols Header_Hooks_Test.hh_magma",
       "  qualifiers: none",
       "Header_Reading Header_Hooks_Test.hh_magma",
       "  clause 1",
       "Header_Checked Header_Hooks_Test.hh_magma over \<S>",
       "Header_Symbols Header_Hooks_Test.hh_loop",
       "  qualifiers: below, side, above",
       "Where_Reading Header_Hooks_Test.hh_loop",
       "  views: none",
       "  clause 1",
       "  clause 2",
       "Where_Reading Header_Hooks_Test.hh_loop",
       "  views: below of Header_Hooks_Test.hh_rel, side of Header_Hooks_Test.hh_rel",
       "  clause 1",
       "  clause 2",
       "Header_Reading Header_Hooks_Test.hh_loop",
       "  clause 1",
       "  clause 2",
       "Header_Checked Header_Hooks_Test.hh_loop over \<S>"]);
  (*the mixfix of a field*)
  val _ =
    \<^assert> (exists (fn s =>
      String.isPrefix "  mul :: " s andalso String.isSuffix " (infixl \<open>\<odot>\<close> 70)" s) heard);
  (*Header_Reading has each assumption by its name, in the order of the header*)
  val _ =
    \<^assert> (exists (fn s =>
      String.isPrefix "  clause 2: left: " s andalso String.isSubstring "; right: " s) heard);
  (*so has Header_Checked, each closed over the variables of its for*)
  val _ =
    \<^assert> (map (#1 o the o first_field ":") (List.drop (heard, length heard - 3)) =
      ["  unit_in", "  left", "  right"]);
  val _ = \<^assert> (String.isSubstring "\<And>x." (List.last heard));
\<close>


section \<open>Removed, the hooks hear nothing\<close>

setup \<open>fn thy =>
  Context.theory_map
   (Concept_Package.Header_Symbols.remove' (0, thy) #>
    Concept_Type.Where_Reading.remove' (0, thy) #>
    Concept_Package.Header_Reading.remove' (0, thy) #>
    Concept_Package.Header_Checked.remove' (0, thy)) thy
\<close>

concept 'a hh_after = "'a hh_rel" + assumes refl: "le x x"

ML \<open>
  val _ = \<^assert> (length (! HH.lines) = length heard);
\<close>


section \<open>What Header_Reading hands back is checked\<close>

text \<open>a hook that hands back another proposition for the assumption one, in a marked context:
  the fact of one says that proposition, that of two what is written.  Header_Checked is given
  the same, two over the structure, in the marked context\<close>

setup \<open>
  Context.theory_map
   (Concept_Package.Header_Reading.add 1 (fn _ => fn (ctxt, assumptions) =>
      (HH.Mark.put true ctxt,
        (map o map) (fn (a, props) =>
            if Binding.name_of a = "one" then (a, [\<^prop>\<open>True\<close>]) else (a, props))
          assumptions)) #>
    Concept_Package.Header_Checked.add 1 (fn {context, S, assumptions, ...} => fn () =>
      HH.lines :=
        (if HH.Mark.get context then "marked" else "not marked") ::
        map (fn (a, props) =>
          Binding.name_of a ^
            (if props = [\<^prop>\<open>True\<close>] then " True"
             else if forall (fn prop => Term.add_frees prop [] = [Term.dest_Free S]) props
             then " over S"
             else " other"))
          assumptions))
\<close>

concept 'a hh_handed = w :: 'a + assumes one: "w = w" and two: "w = w"

ML \<open>
  fun said th = Logic.strip_imp_concl (Thm.prop_of th);
  val _ = \<^assert> (said @{thm hh_handed.one} aconv \<^prop>\<open>True\<close>);
  val _ = \<^assert> (not (said @{thm hh_handed.two} aconv \<^prop>\<open>True\<close>));
  val _ = \<^assert> (! HH.lines = ["marked", "one True", "two over S"]);
\<close>

end
