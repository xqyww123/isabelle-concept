(*datatypes in the block of a concept: the short name of a datatype is an entry, and the package
  reads the recursive occurrences by it; a typedef*)
theory Type_Notation_Datatype_Test
  imports Type_Notation_Test
begin

context monoid begin

datatype tr = Lf | Nd tr tr
datatype 'b tl = Nl | Cn 'b "'b tl"
datatype t2 = A tr | B "tr list" "nat tl"

ML \<open>
  val ctxt = \<^context>;
  val thy = \<^theory>;
  val tr = Type (\<^type_name>\<open>monoid.tr\<close>, []);
  val _ = \<^assert> (Syntax.read_typ ctxt "tr" = tr);
  val _ = \<^assert> (Syntax.read_typ ctxt "nat tl" = Type (\<^type_name>\<open>monoid.tl\<close>, [\<^typ>\<open>nat\<close>]));
  (*the recursive occurrences are the datatype itself*)
  val _ = \<^assert> (Sign.the_const_type thy \<^const_name>\<open>monoid.Nd\<close> = tr --> tr --> tr);
  val _ = \<^assert> (Sign.the_const_type thy \<^const_name>\<open>monoid.A\<close> =
    tr --> Type (\<^type_name>\<open>monoid.t2\<close>, []));
\<close>

text \<open>the types that the package makes for itself are concealed and have no short name\<close>

datatype big = B1 nat nat nat | B2 big big big | B3 nat big

ML \<open>
  val space = Proof_Context.type_space \<^context>;
  val concealed =
    Name_Space.fold_table (fn (c, _) =>
        if Name_Space.is_concealed space c andalso
          String.isPrefix (Context.theory_base_name \<^theory> ^ ".monoid.") c
        then cons c else I)
      (#types (Type.rep_tsig (Proof_Context.tsig_of \<^context>))) [];
  val _ = \<^assert> (not (null concealed));
  val _ =
    \<^assert> (forall (not o Concept_Type_Notation_Table.is_key \<^theory> o Long_Name.base_name)
      concealed);
  val _ = \<^assert> (Syntax.read_typ \<^context> "big" = Type (\<^type_name>\<open>monoid.big\<close>, []));
\<close>

lemma "(x :: tr) = x" by simp

end

text \<open>a concept with a type of its own declares the name again\<close>

context group begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "tr" = Type (\<^type_name>\<open>monoid.tr\<close>, []))\<close>
datatype tr = X | Y tr
ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "tr" = Type (\<^type_name>\<open>group.tr\<close>, []));
  val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>group.Y\<close> =
    Type (\<^type_name>\<open>group.tr\<close>, []) --> Type (\<^type_name>\<open>group.tr\<close>, []));
\<close>
end

context monoid begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "tr" = Type (\<^type_name>\<open>monoid.tr\<close>, []))\<close>
end

context comm_group begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "tr" = Type (\<^type_name>\<open>group.tr\<close>, []))\<close>
end

text \<open>a typedef in the block of a concept: its type is read by its short name\<close>

context monoid begin
typedef w = "{True}" by blast
ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "w" = Type (\<^type_name>\<open>monoid.w\<close>, []));
  (*by its entry: the block has no alias*)
  val _ = \<^assert> (not (declared \<^context> "w"));
\<close>
end

end
