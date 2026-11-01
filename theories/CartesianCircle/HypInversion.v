(** Inversion of the judgmental equality of types of C3 under any
    cofibration hypotheses, for the checker. A type is read with the
    head [whd] gives it under the hypotheses, which unfolds the Glue
    types whose cofibration they entail; it equals that reading
    (Whd.v), and
    under consistent hypotheses a type equal to a Π, Σ or path type is
    read with that head. Equal Π and Σ types have equal domains and
    families under any hypotheses, glued from the prime lists below
    them (Primes.v), as PathInversion.v gives for path types from
    their instances; a type equal to a Glue type whose cofibration prime hypotheses do not
    entail is read as a Glue type, with the parts of Injectivity.v's
    [glue_eq]. Part (d8a) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's HypInversion.v
    (CartesianGlue), unchanged but for its imports, which follows
    C1c's [Injectivity.v] and [CheckerCases.v] (CartesianPiSigma), where every type equal to one
    of a binding or path head has that head under consistent
    hypotheses. Departure from C1c: under hypotheses that are not
    prime, a Glue type may have different heads on different faces
    (Injectivity.v's header), so injectivity is glued from the prime
    faces, and the inversion of Glue types is stated under prime
    hypotheses only.

    System: CartesianCircle. Layer: syntactic metatheory.
    Dependencies: CartesianCircle.Primes, CartesianCircle.Inversion,
    CartesianCircle.Injectivity, CartesianCircle.TypingInversion,
    CartesianCircle.Renaming, CartesianCircle.Presupposition, CartesianCircle.Whd,
    CartesianInterval.Decision, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianCircle Require Import Primes Inversion Injectivity TypingInversion Renaming
  Presupposition Whd.
Import ListNotations.

(** * Heads under consistent hypotheses *)

Lemma head_keep phi Gamma T B :
  ~ entails phi cbot -> ty_eq phi Gamma T B ->
  exists psi, cof_prime psi /\ cof_le psi phi /\
    head_eq psi Gamma T B /\ whd psi T = whd phi T.
Proof.
  intros Hc E; destruct (whd_keep phi T Hc) as (psi & Hp & Hle & Hw).
  exists psi; split; [exact Hp |]; split; [exact Hle |].
  split; [exact (ty_eq_inv _ _ _ _ E _ Hp Hle) | exact Hw].
Qed.

Lemma pi_head phi Gamma T A B :
  ~ entails phi cbot -> ty_eq phi Gamma T (TPi A B) -> exists A' B', whd phi T = TPi A' B'.
Proof.
  intros Hc E; destruct (head_keep _ _ _ _ Hc E)
    as (psi & _ & _ & H & Hw); unfold head_eq in H; rewrite Hw in H; cbn in H.
  destruct (whd phi T); try contradiction; eauto.
Qed.

Lemma sigma_head phi Gamma T A B :
  ~ entails phi cbot -> ty_eq phi Gamma T (TSigma A B) -> exists A' B', whd phi T = TSigma A' B'.
Proof.
  intros Hc E; destruct (head_keep _ _ _ _ Hc E)
    as (psi & _ & _ & H & Hw); unfold head_eq in H; rewrite Hw in H; cbn in H.
  destruct (whd phi T); try contradiction; eauto.
Qed.

Lemma path_head phi Gamma T A a0 a1 :
  ~ entails phi cbot -> ty_eq phi Gamma T (TPath A a0 a1) ->
  exists A' b0 b1, whd phi T = TPath A' b0 b1.
Proof.
  intros Hc E; destruct (head_keep _ _ _ _ Hc E)
    as (psi & _ & _ & H & Hw); unfold head_eq in H; rewrite Hw in H; cbn in H.
  destruct (whd phi T); try contradiction; eauto.
Qed.

(** * Injectivity of Π and Σ types *)

Lemma fam_eq_binder_hyp psi Gamma A B A' B' :
  wf_ty psi Gamma A ->
  fam_eq psi (A :: Gamma) (ty_ren S A) (ty_ren (up_ren S) B) (ty_ren S A')
    (ty_ren (up_ren S) B') ->
  ty_eq psi (A :: Gamma) B B'.
Proof.
  intros HA [_ H]; pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA) as HG'.
  specialize (H (var 0) HG' (T_var _ _ _ _ HG' (in_here _ _))).
  now rewrite !ty_subst1_var0_shift in H.
Qed.

Lemma pi_inj_prime psi Gamma A B A' B' :
  cof_prime psi -> ty_eq psi Gamma (TPi A B) (TPi A' B') ->
  ty_eq psi Gamma A A' /\ ty_eq psi (A :: Gamma) B B'.
Proof.
  intros Hp E; destruct (ty_eq_wf_ty _ _ _ _ E) as [[HA _]%wf_pi_inv _].
  pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA) as HG'.
  split; [exact (proj1 (ty_eq_inv _ _ _ _ E _ Hp (cof_le_refl _))) |].
  apply (fam_eq_binder_hyp _ _ _ _ A' _ HA).
  exact (ty_eq_inv _ _ _ _ (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift Gamma A) HG' E) _ Hp
    (cof_le_refl _)).
Qed.

Lemma sigma_inj_prime psi Gamma A B A' B' :
  cof_prime psi -> ty_eq psi Gamma (TSigma A B) (TSigma A' B') ->
  ty_eq psi Gamma A A' /\ ty_eq psi (A :: Gamma) B B'.
Proof.
  intros Hp E; destruct (ty_eq_wf_ty _ _ _ _ E) as [[HA _]%wf_sigma_inv _].
  pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA) as HG'.
  split; [exact (proj1 (ty_eq_inv _ _ _ _ E _ Hp (cof_le_refl _))) |].
  apply (fam_eq_binder_hyp _ _ _ _ A' _ HA).
  exact (ty_eq_inv _ _ _ _ (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift Gamma A) HG' E) _ Hp
    (cof_le_refl _)).
Qed.

(** Glued from the prime lists below the hypotheses. *)
Lemma binding_inj_hyp phi Gamma A B A' B' :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> wf_ty phi Gamma A' ->
  wf_ty phi (A' :: Gamma) B' ->
  (forall psi, cof_prime psi -> cof_le psi phi ->
     ty_eq psi Gamma A A' /\ ty_eq psi (A :: Gamma) B B') ->
  ty_eq phi Gamma A A' /\ ty_eq phi (A :: Gamma) B B'.
Proof.
  intros HA HB HA' HB' H.
  assert (EA : ty_eq phi Gamma A A') by (apply ty_eq_primes; auto; intros; now apply H).
  split; [exact EA |]; apply ty_eq_primes; [exact HB | | intros; now apply H].
  exact (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA EA _ HB').
Qed.

Theorem pi_inj_hyp phi Gamma A B A' B' :
  ty_eq phi Gamma (TPi A B) (TPi A' B') ->
  ty_eq phi Gamma A A' /\ ty_eq phi (A :: Gamma) B B'.
Proof.
  intros E; destruct (ty_eq_wf_ty _ _ _ _ E) as [[HA HB]%wf_pi_inv [HA' HB']%wf_pi_inv].
  apply binding_inj_hyp; auto; intros psi Hp Hle.
  exact (pi_inj_prime _ _ _ _ _ _ Hp (ty_eq_cof_le _ _ _ _ _ E Hle)).
Qed.

Theorem sigma_inj_hyp phi Gamma A B A' B' :
  ty_eq phi Gamma (TSigma A B) (TSigma A' B') ->
  ty_eq phi Gamma A A' /\ ty_eq phi (A :: Gamma) B B'.
Proof.
  intros E; destruct (ty_eq_wf_ty _ _ _ _ E) as [[HA HB]%wf_sigma_inv [HA' HB']%wf_sigma_inv].
  apply binding_inj_hyp; auto; intros psi Hp Hle.
  exact (sigma_inj_prime _ _ _ _ _ _ Hp (ty_eq_cof_le _ _ _ _ _ E Hle)).
Qed.

(** * Glue types under prime hypotheses *)

(** A type equal to a Glue type whose cofibration prime hypotheses do
    not entail is read as a Glue type, with the parts of [glue_eq]. *)
Theorem glue_inv_prime phi Gamma a T f B X :
  cof_prime phi -> ~ entails phi a -> ty_eq phi Gamma (TGlue a T f B) X ->
  exists a' T' f' B', whd phi X = TGlue a' T' f' B' /\
    glue_eq phi Gamma a T f B a' T' f' B'.
Proof.
  intros Hp Ha E; pose proof (ty_eq_inv _ _ _ _ E _ Hp (cof_le_refl _)) as H.
  unfold head_eq in H; rewrite (whd_glue_out _ _ _ _ _ Ha) in H.
  destruct (whd phi X); try contradiction; eauto 6.
Qed.
