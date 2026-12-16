theory Rewrite_Test
  imports Concept.Concept "HOL-Library.Rewrite"
begin

text \<open>The proof method rewrite with patterns that write notation of a concept: the abstraction of
  a trigger is no binder of the pattern, as its binder is no variable name (design 2.2, 9.1; the
  patch of src/HOL/Library/rewrite.ML).  Every failed check fails the build.\<close>

concept 'a rgrp = rcar :: "'a set" + rmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<otimes>\<close> 70)

consts fr :: "'a rgrp \<Rightarrow> 'a rgrp"
consts fg :: "('a \<Rightarrow> 'a rgrp) \<Rightarrow> 'a rgrp"

ML \<open>
  (*the payloads of the triggers in a parsed term: the binder, and the key that dest_trigger
    gives; the binder is no variable name*)
  fun payloads (Const (c, _) $ (u as Abs (x, _, b))) =
        (if c = Concept_Notation.trigger_head
         then [(x, Option.map #1 (Concept_Notation.dest_trigger (Const (c, dummyT) $ u)))] else []) @
        payloads b
    | payloads (t $ u) = payloads t @ payloads u
    | payloads (Abs (_, _, b)) = payloads b
    | payloads _ = [];
  val _ =
    [("rcar", "rcar"), ("rcar\<^bsub>G\<^esub>", "rcar"), ("x \<otimes> y", "_infix_otimes"),
     ("x \<otimes>\<^bsub>G\<^esub> y", "_infix_otimes")]
    |> List.app (fn (s, key) =>
      (case payloads (Syntax.parse_term \<^context> s) of
        [(x, SOME k)] =>
          if k = key andalso
            is_none (try (Proof_Context.add_fixes [(Binding.name x, NONE, NoSyn)]) \<^context>)
          then () else error ("Unexpected payload of " ^ quote s ^ ": " ^ quote x)
      | _ => error ("Not one payload in " ^ quote s)));
\<close>

text \<open>the hole on an operand: a symbol, bare and with its structure written; a name, bare and with
  its structure written\<close>

lemma fixes G :: "'a rgrp" (structure) and x y w z :: 'a assumes e: "y = w" and g: "x \<otimes> w = z"
  shows "x \<otimes> y = z"
  by (rewrite at "x \<otimes> \<hole>" e) (rule g)

lemma fixes G :: "'a rgrp" (structure) and x y w z :: 'a assumes e: "y = w" and g: "x \<otimes> w = z"
  shows "x \<otimes> y = z"
  by (rewrite in "x \<otimes> \<hole>" e) (rule g)

lemma fixes G :: "'a rgrp" and x y w z :: 'a assumes e: "y = w" and g: "x \<otimes>\<^bsub>G\<^esub> w = z"
  shows "x \<otimes>\<^bsub>G\<^esub> y = z"
  by (rewrite at "x \<otimes>\<^bsub>G\<^esub> \<hole>" e) (rule g)

lemma fixes G :: "'a rgrp" (structure) and A B C :: "'a set" assumes e: "A = B" and g: "rcar \<union> B = C"
  shows "rcar \<union> A = C"
  by (rewrite at "rcar \<union> \<hole>" e) (rule g)

lemma fixes G :: "'a rgrp" and A B C :: "'a set" assumes e: "A = B" and g: "rcar\<^bsub>G\<^esub> \<union> B = C"
  shows "rcar\<^bsub>G\<^esub> \<union> A = C"
  by (rewrite at "rcar\<^bsub>G\<^esub> \<union> \<hole>" e) (rule g)

text \<open>the hole in the written structure, of a symbol and of a name; inside a compound structure\<close>

lemma fixes G H :: "'a rgrp" and x y z :: 'a assumes e: "G = H" and g: "x \<otimes>\<^bsub>H\<^esub> y = z"
  shows "x \<otimes>\<^bsub>G\<^esub> y = z"
  by (rewrite at "x \<otimes>\<^bsub>\<hole>\<^esub> y" e) (rule g)

lemma fixes G H :: "'a rgrp" and A C :: "'a set" assumes e: "G = H" and g: "rcar\<^bsub>H\<^esub> \<union> A = C"
  shows "rcar\<^bsub>G\<^esub> \<union> A = C"
  by (rewrite at "rcar\<^bsub>\<hole>\<^esub> \<union> A" e) (rule g)

lemma fixes G H :: "'a rgrp" and A C :: "'a set" assumes e: "G = H" and g: "rcar\<^bsub>H\<^esub> \<union> A = C"
  shows "rcar\<^bsub>G\<^esub> \<union> A = C"
  by (rewrite in "rcar\<^bsub>\<hole>\<^esub>" e) (rule g)

lemma fixes G H :: "'a rgrp" and A C :: "'a set" assumes e: "G = H" and g: "rcar\<^bsub>fr H\<^esub> \<union> A = C"
  shows "rcar\<^bsub>fr G\<^esub> \<union> A = C"
  by (rewrite at "rcar\<^bsub>fr \<hole>\<^esub> \<union> A" e) (rule g)

text \<open>binders that the pattern writes: around the trigger, inside the written structure, around
  an operand; one named as a name key\<close>

lemma fixes G H :: "'a rgrp" and x :: 'a and F assumes e: "G = H"
  and g: "(\<lambda>u. x \<otimes>\<^bsub>H\<^esub> u) = F"
  shows "(\<lambda>u. x \<otimes>\<^bsub>G\<^esub> u) = F"
  by (rewrite at "\<lambda>u. x \<otimes>\<^bsub>\<hole>\<^esub> u" e) (rule g)

lemma fixes G H :: "'a rgrp" and F assumes e: "G = H" and g: "(\<lambda>u. rcar\<^bsub>H\<^esub> \<union> u) = F"
  shows "(\<lambda>u. rcar\<^bsub>G\<^esub> \<union> u) = F"
  by (rewrite at "\<lambda>u. rcar\<^bsub>\<hole>\<^esub> \<union> u" e) (rule g)

lemma fixes G H :: "'a rgrp" and x y z :: 'a assumes e: "G = H"
  and g: "x \<otimes>\<^bsub>fg (\<lambda>u. H)\<^esub> y = z"
  shows "x \<otimes>\<^bsub>fg (\<lambda>u. G)\<^esub> y = z"
  by (rewrite at "x \<otimes>\<^bsub>fg (\<lambda>u. \<hole>)\<^esub> y" e) (rule g)

lemma fixes G :: "'a rgrp" (structure) and y w :: 'a and F assumes e: "y = w"
  and g: "(\<lambda>u. u \<otimes> w) = F"
  shows "(\<lambda>u. u \<otimes> y) = F"
  by (rewrite at "\<lambda>u. u \<otimes> \<hole>" e) (rule g)

lemma fixes G :: "'a rgrp" (structure) and A B :: "'a set" and F assumes e: "A = B"
  and g: "(\<lambda>rcar::'a set. rcar \<union> B) = F"
  shows "(\<lambda>rcar::'a set. rcar \<union> A) = F"
  by (rewrite at "rcar \<union> \<hole>" in "\<lambda>rcar. \<hole>" e) (rule g)

text \<open>without notation of a concept\<close>

lemma fixes x y w z :: nat assumes e: "y = w" and g: "x * w = z" shows "x * y = z"
  by (rewrite at "x * \<hole>" e) (rule g)

lemma "(\<lambda>x::nat. x + 0) = (\<lambda>x. x)"
  by (rewrite in "\<lambda>x. \<hole>" add_0_right) (rule refl)

end
