(** The laws of the head a type of C3 is read with under cofibration
    hypotheses (Injectivity.v's [whd], which unfolds the Glue types
    whose cofibration they entail): reading is idempotent, does not
    grow a type, and gives a type it equals. Used by the decision of
    type equality (TypeDecision.v), part (d5) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C2's Whd.v (CartesianGlue), with
    the circle's head, which reading leaves. C2's laws of plainness,
    of stronger hypotheses and of prime lists are not restated: C3's
    decision does not use them before the experiment on lifting
    plainness (docs/system-map.md, "Experiments") decides its part
    (d7).

    System: CartesianCircle. Layer: syntactic metatheory.
    Dependencies: CartesianCircle.Injectivity, CartesianCircle.NormalForms,
    CartesianCircle.CofStability, CartesianCircle.Restriction,
    CartesianInterval.Decision, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianCircle Require NormalForms.
From Loquat.CartesianCircle Require Import Injectivity CofStability Restriction.
Import ListNotations.

Local Notation ty_size := NormalForms.ty_size.

(** * Reading *)

Lemma whd_idem psi A : whd psi (whd psi A) = whd psi A.
Proof.
  induction A as [| | | | a T IHT f B _ |]; cbn; auto.
  destruct (entails_dec psi a) as [Ha | Ha]; [exact IHT |]; cbn.
  now destruct (entails_dec psi a).
Qed.

Lemma whd_size psi A : ty_size (whd psi A) <= ty_size A.
Proof.
  induction A as [| | | | a T IHT f B _ |]; cbn; auto.
  destruct (entails_dec psi a); cbn; lia.
Qed.

Lemma whd_glue_not psi a T f B : whd psi (TGlue a T f B) = TGlue a T f B -> ~ entails psi a.
Proof.
  cbn; destruct (entails_dec psi a) as [Ha | Ha]; [| auto].
  intros E; pose proof (f_equal ty_size E) as Es; pose proof (whd_size psi T); cbn in Es; lia.
Qed.

(** * A type equals its reading *)

Lemma whd_eq_hyp phi Gamma A :
  wf_ty phi Gamma A -> wf_ty phi Gamma (whd phi A) /\ ty_eq phi Gamma A (whd phi A).
Proof.
  induction A as [| | | | a T IHT f B _ |]; intros HA;
    try (split; [exact HA | exact (TE_refl _ _ _ HA)]).
  cbn; destruct (entails_dec phi a) as [Ha | Ha]; [| split; [exact HA | exact (TE_refl _ _ _ HA)]].
  pose proof (proj1 (proj2 (wf_glue_inv _ _ _ _ _ _ HA))) as HT.
  destruct (IHT (proj1 (proj2 judg_cof_le) _ _ _ HT _ (cof_le_cut _ _ Ha))) as [HT' E].
  split; [exact HT' | exact (TE_trans _ _ _ _ _ (TE_glue_face _ _ _ _ _ _ HA Ha) E)].
Qed.

Lemma whd_iff phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  ty_eq phi Gamma A B <-> ty_eq phi Gamma (whd phi A) (whd phi B).
Proof.
  intros HA HB; destruct (whd_eq_hyp _ _ _ HA) as [_ EA], (whd_eq_hyp _ _ _ HB) as [_ EB].
  split; intros E.
  - exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EA) (TE_trans _ _ _ _ _ E EB)).
  - exact (TE_trans _ _ _ _ _ EA (TE_trans _ _ _ _ _ E (TE_sym _ _ _ _ EB))).
Qed.

