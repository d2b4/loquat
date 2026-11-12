(** Consistency and canonicity of C2-Plain, from its normalization by
    evaluation. If [true] and [false] were equal at the booleans in
    the empty context, completeness (NbeCompleteness.v) would read both
    back, at some fuel each, to one normal form; but at any fuel that
    reads them back at all, they read back to themselves. And a closed
    boolean reads back, at some fuel, to a normal form it is related to
    (Soundness.v), which is [true] or [false], since no neutral is
    closed and a Glue type off its cofibration is not the booleans
    (Injectivity.v); so it is judgmentally equal to one of them.

    Source: Written here, following C2's Consistency.v (CartesianGlue)
    for consistency; canonicity, which C2's row does not have, as Huber
    states it (Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    §1, p. 1: a natural number in a context of only dimension names is
    judgmentally equal to a numeral), at the booleans, in the empty
    context, whose terms may still name dimensions, from the normal
    forms of the experiment "Soundness of (a′) on C2-Plain".
    Departure: Huber (§1, p. 1, and Corollary 4.21, p. 29) states it
    for [N] and gives a unique numeral; here [bool] stands for [N], and
    [canonicity] gives [true] or [false] without uniqueness, which
    follows from [consistency] but is not stated.

    System: CartesianGlue_Plain. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue_Plain Require Import NbeCompleteness Soundness NfOfInv Injectivity.
Import ListNotations.

(** * Consistency *)

(** At fuel 0 the normalization function returns [None]; at any other
    fuel it reads [true] and [false] back to themselves. *)
Theorem consistency : ~ tm_eq [] [] ttrue tfalse TBool.
Proof.
  intros H; destruct (nbe_complete _ _ _ _ H) as (v & ([|n] & Hn) & ([|m] & Hm));
    cbn in Hn, Hm; congruence.
Qed.

(** * Canonicity *)

(** No neutral is closed. *)
Lemma ne_of_closed u e A : ~ ne_of [] u e A.
Proof.
  remember [] as Gamma eqn:EG; intros H; induction H; subst; auto.
  destruct (var_inv _ _ _ _ H) as (B & Hn & _); inversion Hn.
Qed.

(** A Glue type off its cofibration is not the booleans. *)
Lemma glue_not_bool c T e B :
  ~ entails [] c -> ~ ty_eq [] [] (TGlue c T e B) TBool.
Proof.
  intros Hc H; pose proof (ty_eq_inv _ _ _ _ H [] Decision.cof_prime_nil (cof_le_refl _)) as Hh.
  unfold head_eq in Hh; cbn in Hh; destruct (Decision.entails_dec [] c); tauto.
Qed.

Theorem canonicity t :
  has_ty [] [] t TBool -> tm_eq [] [] t ttrue TBool \/ tm_eq [] [] t tfalse TBool.
Proof.
  intros Ht; destruct (nbe_norm _ _ _ Ht) as (v & n & Hn).
  destruct (nf_of_inv _ _ _ _ (nbe_sound _ _ _ _ _ Ht Hn)) as (w0 & A0 & Hr & E & EA).
  destruct v; cbn in Hr.
  all: try solve [destruct Hr as [_ Hr]; exfalso; exact (ne_of_closed _ _ _ Hr)].
  - destruct Hr as [-> Hr]; left; exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E) Hr).
  - destruct Hr as [-> Hr]; right; exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E) Hr).
  - destruct Hr as (c0 & T0 & f0 & g0 & B0 & es0 & -> & _ & _ & Hc & _).
    exfalso; exact (glue_not_bool _ _ _ _ Hc EA).
Qed.
