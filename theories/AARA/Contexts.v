(** Lemmas about sharing and splitting contexts in amortized resource
    analysis: every type shares with its potential-free copy, splits
    append and commute with inserting a variable at an index, and
    looking a variable up after an insertion.

    Source: Written here. Sharing follows the sharing operation of
    Hoffmann, Aehlig and Hofmann (Multivariate Amortized Resource
    Analysis, POPL 2011, preprint of 2010-11-08, §6, Lemma 6, p. 8); the
    insertion relation is that of `Linear/Contexts.v`.

    System: AARA. Layer: syntactic metatheory.
    Dependencies: AARA.Syntax, AARA.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.AARA Require Import Syntax Typing.
Import ListNotations.

(** * Potential-free types *)

Fixpoint zero (A : ty) : ty :=
  match A with
  | TPair A B => TPair (zero A) (zero B)
  | TList _ A => TList 0 (zero A)
  | A => A
  end.

Lemma share_zero A : share A A (zero A).
Proof.
  induction A; simpl; constructor; auto.
Qed.

Definition zeros (G : ctx) : ctx := map zero G.

Lemma split_zeros G : split G G (zeros G).
Proof. induction G; constructor; auto using share_zero. Qed.

(** * Splitting *)

Lemma split_app G G1 G2 D D1 D2 :
  split G G1 G2 -> split D D1 D2 -> split (G ++ D) (G1 ++ D1) (G2 ++ D2).
Proof. induction 1; intros HD; simpl; [exact HD | constructor; auto]. Qed.

Lemma split_length G G1 G2 :
  split G G1 G2 -> length G1 = length G /\ length G2 = length G.
Proof. induction 1; simpl; [auto | lia]. Qed.

Lemma split_nil G1 G2 : split [] G1 G2 -> G1 = [] /\ G2 = [].
Proof. intros H. inversion H. auto. Qed.

(** * Insertion at an index *)

(** [ins a k G G']: [G'] is [G] with [a] inserted at index [k]. *)
Inductive ins (a : ty) : nat -> ctx -> ctx -> Prop :=
| ins_here G : ins a 0 G (a :: G)
| ins_there k b G G' : ins a k G G' -> ins a (S k) (b :: G) (b :: G').

(** A split of a context with an inserted variable shares that variable
    and splits the rest. *)
Lemma split_ins_inv G' H1 H2 G k A :
  split G' H1 H2 -> ins A k G G' ->
  exists A1 A2 H1' H2', share A A1 A2 /\ ins A1 k H1' H1 /\
    ins A2 k H2' H2 /\ split G H1' H2'.
Proof.
  intros Hs Hi. revert H1 H2 Hs.
  induction Hi as [G | k b G G' Hi IH]; intros H1 H2 Hs;
    inversion Hs as [| A0 A1 A2 G0 G1 G2 Hsh Hs']; subst.
  - exists A1, A2, G1, G2. repeat split; [assumption | constructor
      | constructor | assumption].
  - destruct (IH _ _ Hs') as (B1 & B2 & H1' & H2' & Hb & Hi1 & Hi2 & Hsp).
    exists B1, B2, (A1 :: H1'), (A2 :: H2').
    repeat split; [assumption | constructor; assumption
      | constructor; assumption | constructor; assumption].
Qed.

(** Looking up a variable after inserting [A] at [k]. *)
Lemma nth_ins_inv G G' k A x B :
  ins A k G G' -> nth_error G' x = Some B ->
  (x = k /\ B = A) \/ (x < k /\ nth_error G x = Some B) \/
  (k < x /\ nth_error G (pred x) = Some B).
Proof.
  intros Hi. revert x. induction Hi as [G | k b G G' Hi IH]; intros x Hx.
  - destruct x as [|x]; simpl in Hx.
    + left. injection Hx as ->. auto.
    + right; right. split; [lia | exact Hx].
  - destruct x as [|x]; simpl in Hx.
    + right; left. split; [lia | exact Hx].
    + destruct (IH _ Hx) as [[-> ->] | [[Hlt Hy] | [Hlt Hy]]].
      * left. auto.
      * right; left. split; [lia | exact Hy].
      * right; right. split; [lia |]. destruct x; [lia | exact Hy].
Qed.
