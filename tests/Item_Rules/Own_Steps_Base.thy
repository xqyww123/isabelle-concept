(*The concepts and helpers of the tests of the steps at the fact handed over itself
  (CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md; 13.2, 13.3 and 34 of CONCEPT_DESIGN_B_REASONING.md):
  bag, whose list is empty, with the extraction rule pb and the forward-use rule bq; a hand-over
  in a proof and a declaration in a theory, each with what it leaves, written to the output of
  the test*)
theory Own_Steps_Base
  imports Items_Base
begin

concept 'a bag = elems :: "'a set"

axiomatization bprod :: "'a bag \<Rightarrow> 'b bag \<Rightarrow> ('a \<times> 'b) bag"
  and relb :: "'a bag \<Rightarrow> bool"
  where pb: "bag (bprod B C) \<Longrightarrow> bag B"
    and bq: "bag B \<Longrightarrow> relb B"

axiomatization Ba :: "int bag" and Bb :: "int bag" and Bc :: "int bag"

declare pb [concept_extraction] and bq [concept_extraction]

ML \<open>
structure OS =
struct

structure R = Concept_Reasoner;

(*What a hand-over leaves: its context, the entries that it adds, the pieces of work that the
  limit has stopped, each with its names, the facts noted capped, each with its limit, and its
  warnings, each on one line, the lines of the trace among them*)
type seen =
 {ctxt: Proof.context, new: term list, pieces: (term * term list) list,
  capped: (term * int) list, said: string list};

fun one_line w = space_implode " / " (split_lines w);
fun show_pieces ctxt pieces =
  commas (map (fn (k, names) =>
    IT.show ctxt k ^ " under {" ^ commas (map (IT.show ctxt) names) ^ "}") pieces);

(*s handed over at the limit n, as a statement with extract_concepts hands it, under the trace;
  what it leaves is noted with the tag*)
fun hand note tag n s ctxt : seen =
  let
    val ctxt1 = ctxt |> Config.put R.extraction_limit n |> Config.put R.extraction_trace true;
    val (ths, ctxt2) = Assumption.add_assumes [Thm.cterm_of ctxt1 (IT.prop ctxt1 s)] ctxt1;
    val earlier = #entries (R.contextual_contents ctxt2);
    val (ctxt3, warnings) = IT.warned (R.extract_concepts ths) ctxt2;
    val new = subtract (op aconv) earlier (#entries (R.contextual_contents ctxt3));
    val {capped, stopped} = R.destruction_state ctxt3;
    val said = map one_line warnings;
    val _ = note ("== " ^ tag ^ ": " ^ s ^ " at the limit " ^ string_of_int n);
    val _ = note ("   new entries: " ^ commas (map (IT.show ctxt3) new));
    val _ = note ("   capped: " ^
      commas (map (fn (k, m) => IT.show ctxt3 k ^ " at " ^ string_of_int m) capped) ^
      " | pieces: " ^ show_pieces ctxt3 stopped);
    val _ = List.app (fn w => note ("   message: " ^ w)) said;
  in {ctxt = ctxt3, new = new, pieces = stopped, capped = capped, said = said} end;

(*the next hand-over in the context that the last one left*)
fun next note tag n s ({ctxt, ...}: seen) = hand note tag n s ctxt;

(*what is said: the trace that continued k pieces of work in this traversal, met at the entry e
  given as text where it is given, as the trace prints it, its line breaks and spaces left out;
  that did not continue some; the limit's line*)
fun pieces_of_work 1 = "1 piece of work" | pieces_of_work k = string_of_int k ^ " pieces of work";
fun continued k ({said, ...}: seen) =
  exists (String.isPrefix
    ("concept extraction continued " ^ pieces_of_work k ^ " that the limit had stopped /")) said;
val squeeze = String.translate (fn c => if Char.isSpace c orelse c = #"/" then "" else str c);
fun continued_at ctxt k e (seen as {said, ...}: seen) =
  continued k seen andalso
  exists (String.isSubstring
      ("entry:" ^ squeeze (IT.clean (Syntax.string_of_term ctxt (IT.prop ctxt e))) ^
        "countedfor:") o squeeze)
    said;
fun continued_any ({said, ...}: seen) =
  exists (String.isPrefix "concept extraction continued") said;
fun not_continued ({said, ...}: seen) =
  exists (String.isPrefix "concept extraction did not continue") said;
fun limit_line ({said, ...}: seen) =
  exists (String.isPrefix "concept extraction stopped at its limit") said;
(*nothing said of the limit: no line, no work stopped, nothing left that the limit stopped*)
fun quiet (seen as {said, ...}: seen) =
  not (limit_line seen) andalso not (not_continued seen) andalso
  not (exists (String.isPrefix "concept extraction stopped the work") said);
fun silent ({said, ...}: seen) = null said;

fun no_pieces ({pieces, ...}: seen) = null pieces;
fun capped_fact ({ctxt, capped, ...}: seen) s =
  AList.lookup (op aconv) capped (R.canonical (IT.prop ctxt s));
fun not_capped seen s = is_none (capped_fact seen s);
(*the context has the entry s, or its rule given as text concludes s*)
fun has ({ctxt, ...}: seen) s = IT.has ctxt s;
fun has_rule ({ctxt, ...}: seen) s rule = IT.has_rule ctxt s rule;
fun in_hand ({ctxt, ...}: seen) s = is_some (R.lookup_fact ctxt (IT.prop ctxt s));
(*the hand-over itself added the entry s*)
fun adds ({ctxt, new, ...}: seen) s =
  exists (fn q => IT.shape q aconv IT.shape (IT.prop ctxt s)) new;
(*a piece of work with the key given as text, named under the entry given as text*)
fun piece_named ({ctxt, pieces, ...}: seen) key name =
  exists (fn (k, names) =>
      k aconv R.canonical (IT.prop ctxt key) andalso
      member (op aconv) names (R.canonical (IT.prop ctxt name)))
    pieces;

(*In a theory: the theorem of this name declared extract_concepts at the limit n, under the
  trace, with what the theory keeps then, the pieces of work and those begun; noted with the
  tag*)
type declared =
 {thy: theory, new: term list, pieces: {kind: int, key: term, names: term list} list,
  begun: (int * term) list, said: string list};

fun declared_thm name thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val toks =
      Token.explode (Thy_Header.get_keywords thy) Position.none "extract_concepts"
      |> filter Token.is_proper;
    val src =
      Attrib.check_src ctxt (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
    val th = Global_Theory.get_thm thy name;
  in #2 (Thm.theory_attributes [Attrib.attribute_global thy src] th thy) end;

fun declare note tag n name thy : declared =
  let
    val thy1 =
      thy |> Config.put_global R.extraction_limit n |> Config.put_global R.extraction_trace true;
    val earlier = R.theory_propositions thy1;
    val (thy2, warnings) = IT.warned (declared_thm name) thy1;
    val ctxt = Proof_Context.init_global thy2;
    val new = subtract (op aconv) earlier (R.theory_propositions thy2);
    val {pieces, begun} = R.stored_work thy2;
    val pieces' =
      map (fn {kind, key, names, ...} => {kind = kind, key = key, names = names}) pieces;
    val said = map one_line warnings;
    val _ = note ("== " ^ tag ^ ": " ^ name ^ " declared at the limit " ^ string_of_int n);
    val _ = note ("   new entries of the theory: " ^ commas (map (IT.show ctxt) new));
    val _ = note ("   kept: " ^
      commas (map (fn {kind, key, names} =>
        string_of_int kind ^ " " ^ IT.show ctxt key ^ " under {" ^
          commas (map (IT.show ctxt) names) ^ "}") pieces') ^
      " | begun: " ^ commas (map (fn (k, key) => string_of_int k ^ " " ^ IT.show ctxt key) begun));
    val _ = List.app (fn w => note ("   message: " ^ w)) said;
  in {thy = thy2, new = new, pieces = pieces', begun = begun, said = said} end;

fun declare_next note tag n name ({thy, ...}: declared) = declare note tag n name thy;

(*a theory below thy, with this name*)
fun below thy name = Theory.begin_theory (name, Position.none) [thy];

(*the context of a proof in the theory*)
fun proof_of ({thy, ...}: declared) = Proof_Context.init_global thy |> Variable.set_body true;

(*the same of a declaration as of a hand-over*)
fun limit_line_d ({said, ...}: declared) =
  exists (String.isPrefix "concept extraction stopped at its limit") said;
fun continued_d ({said, ...}: declared) =
  exists (String.isPrefix "concept extraction continued") said;
fun theory_has ({thy, ...}: declared) s =
  let val p = IT.shape (IT.prop (Proof_Context.init_global thy) s)
  in exists (fn q => IT.shape q aconv p) (R.theory_propositions thy) end;
(*a piece kept at the key given as text, of any kind, named under the entry given as text; a
  piece of the key begun*)
fun kept_named ({thy, pieces, ...}: declared) key name =
  let val ctxt = Proof_Context.init_global thy in
    exists (fn {key = k, names, ...} =>
        IT.shape k aconv IT.shape (IT.prop ctxt key) andalso
        exists (fn n => IT.shape n aconv IT.shape (IT.prop ctxt name)) names)
      pieces
  end;
fun kept_at ({thy, pieces, ...}: declared) key =
  let val ctxt = Proof_Context.init_global thy in
    exists (fn {key = k, ...} => IT.shape k aconv IT.shape (IT.prop ctxt key)) pieces
  end;
fun begun_at ({thy, begun, ...}: declared) key =
  let val ctxt = Proof_Context.init_global thy in
    exists (fn (_, k) => IT.shape k aconv IT.shape (IT.prop ctxt key)) begun
  end;

end
\<close>

end
