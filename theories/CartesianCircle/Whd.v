(** The laws of the head a type of C3 is read with under cofibration
    hypotheses (Injectivity.v's [whd], which unfolds the Glue types
    whose cofibration they entail): reading is idempotent, does not
    grow a type, keeps plainness, gives a type it equals, and reads
    further under stronger hypotheses; a reading is stuck on a Glue
    type's cofibration, and consistent hypotheses have a prime list
    below them (Primes.v) that reads a type as they do. Used by the
    decision of type equality (TypeDecision.v), part (d5) of C3's Dec
    (docs/plans/c3-dec.md), and by the inversion of type equality
    under hypotheses (HypInversion.v), part (d8a).

    Source: Written here, following C2's Whd.v (CartesianGlue), with
    the circle's head, which reading leaves.

    System: CartesianCircle. Layer: syntactic metatheory.
    Dependencies: CartesianCircle.Injectivity, CartesianCircle.Primes,
    CartesianCircle.Plain, CartesianCircle.NormalForms,
    CartesianCircle.CofStability, CartesianCircle.Restriction,
    CartesianInterval.Decision, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianCircle Require NormalForms.
From Loquat.CartesianCircle Require Import Injectivity Primes Plain CofStability Restriction.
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

(** A plain type's head is plain. *)
Lemma plain_whd psi A : plain_ty A -> plain_ty (whd psi A).
Proof.
  induction A as [| | | | a T IHT f B _ |]; cbn; auto.
  destruct (entails_dec psi a); cbn; tauto.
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

(** * Stronger hypotheses and prime lists *)

(** Stronger hypotheses read further. *)
Lemma whd_le psi phi A : cof_le psi phi -> whd psi (whd phi A) = whd psi A.
Proof.
  intros Hle; induction A as [| | | | a T IHT f B _ |]; cbn; auto.
  destruct (entails_dec phi a) as [Ha | Ha]; [| reflexivity].
  rewrite IHT; symmetry; exact (whd_glue_in _ _ _ _ _ (entails_le _ _ _ Ha Hle)).
Qed.

(** The cofibration a reading is stuck on, if any. *)
Definition stuck (A : ty) : cof :=
  match A with
  | TGlue a _ _ _ => a
  | _ => cbot
  end.

Lemma whd_stuck phi A : ~ entails phi cbot -> ~ entails phi (stuck (whd phi A)).
Proof.
  intros Hc; induction A as [| | | | a T IHT f B _ |]; cbn; auto.
  destruct (entails_dec phi a) as [Ha | Ha]; [exact IHT | exact Ha].
Qed.

Lemma whd_unstuck psi A : ~ entails psi (stuck A) -> whd psi A = A.
Proof. destruct A; cbn; auto; intros Ha; exact (whd_glue_out _ _ _ _ _ Ha). Qed.

(** Consistent hypotheses have a prime list below them that reads a
    type as they do. *)
Lemma whd_keep phi A :
  ~ entails phi cbot -> exists psi, cof_prime psi /\ cof_le psi phi /\ whd psi A = whd phi A.
Proof.
  intros Hc; destruct (prime_not _ _ (whd_stuck phi A Hc)) as (psi & Hp & Hle & N).
  exists psi; split; [exact Hp |]; split; [exact Hle |].
  rewrite <- (whd_le _ _ A Hle); exact (whd_unstuck _ _ N).
Qed.
