(** The guarded judgments of C5's completeness model (NbeSemGuard.v):
    their rules of equivalence and conversion, those over every related
    substitution as guarded ones, and the judgments under stronger
    hypotheses. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemJudg.v, whose rules
    these restate over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianTarget Require Export NbeSemGuard.

(** * Equivalence and conversion *)

(** A judgment over every related substitution holds over the guarded
    ones. *)
Lemma cgsem_ty_of phi Gamma P a k A B :
  csem_ty_eq phi (P :: Gamma) A B -> cgsem_ty_eq phi Gamma P a k A B.
Proof.
  intros (HG & l & H); split; [exact HG |]; exists l.
  intros delta tau rho tau' rho' Hs G G' (E & _); exact (H _ _ _ _ _ Hs G G' E).
Qed.

Lemma cgsem_tm_of phi Gamma P a k t u A :
  csem_tm_eq phi (P :: Gamma) t u A -> cgsem_tm_eq phi Gamma P a k t u A.
Proof.
  intros (HA & H); split; [exact (cgsem_ty_of _ _ _ _ _ _ _ HA) |].
  intros delta tau rho tau' rho' Hs G G' (E & _); exact (H _ _ _ _ _ Hs G G' E).
Qed.

Lemma cgsem_ty_sym phi Gamma P a k A B :
  cgsem_ty_eq phi Gamma P a k A B -> cgsem_ty_eq phi Gamma P a k B A.
Proof.
  intros (HG & l & H); split; [exact HG |]; exists l; intros delta tau rho tau' rho' Hs G G' E.
  exact (cteq_sym _ _ _ _ _ _ _ G' G (H _ _ _ _ _ Hs G' G (cgsub_sym _ _ _ _ _ _ _ _ _ _ HG Hs G G' E))).
Qed.

Lemma cgsem_ty_trans phi Gamma P a k A B C :
  cgsem_ty_eq phi Gamma P a k A B -> cgsem_ty_eq phi Gamma P a k B C ->
  cgsem_ty_eq phi Gamma P a k A C.
Proof.
  intros (HG & l & H) (_ & l' & H'); split; [exact HG |].
  exists (max l l'); intros delta tau rho tau' rho' Hs G G' E.
  apply (cteq_trans _ _ _ _ (ty_subst tau' B) rho' delta _ _ _ G G' G').
  - exact (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l l l') (H _ _ _ _ _ Hs G G' E)).
  - apply (cteq_cumu l'); [apply Nat.le_max_r |].
    exact (H' _ _ _ _ _ Hs G' G' (cgsub_refl_r _ _ _ _ _ _ _ _ _ _ HG Hs G G' E)).
Qed.

Lemma cgsem_wf_lr phi Gamma P a k A delta tau rho tau' rho' : cgsem_ty_eq phi Gamma P a k A A ->
  csat delta phi -> cereg rho -> cereg rho' -> cgsub Gamma P a k delta tau rho tau' rho' ->
  exists l, cteq l (ty_subst tau' A) rho' delta (ty_subst tau A) rho delta.
Proof.
  intros (HG & l & H) Hs G G' E; exists l.
  exact (H _ _ _ _ _ Hs G' G (cgsub_sym _ _ _ _ _ _ _ _ _ _ HG Hs G G' E)).
Qed.

Lemma cgsem_tm_sym phi Gamma P a k t u A :
  cgsem_tm_eq phi Gamma P a k t u A -> cgsem_tm_eq phi Gamma P a k u t A.
Proof.
  intros (HA & H); split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E.
  destruct (cgsem_wf_lr _ _ _ _ _ _ _ _ _ _ _ HA Hs G G' E) as (l & T).
  apply (cper_sym _ _ _ _ _ G), (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G' G T)).
  exact (H _ _ _ _ _ Hs G' G (cgsub_sym _ _ _ _ _ _ _ _ _ _ (proj1 HA) Hs G G' E)).
Qed.

Lemma cgsem_tm_trans phi Gamma P a k t u v A :
  cgsem_tm_eq phi Gamma P a k t u A -> cgsem_tm_eq phi Gamma P a k u v A ->
  cgsem_tm_eq phi Gamma P a k t v A.
Proof.
  intros (HA & H) (_ & H'); split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E.
  destruct (cgsem_wf_lr _ _ _ _ _ _ _ _ _ _ _ HA Hs G G' E) as (l & T).
  apply (cper_trans _ _ _ _ _ _ G (H _ _ _ _ _ Hs G G' E)).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G' G T)).
  exact (H' _ _ _ _ _ Hs G' G' (cgsub_refl_r _ _ _ _ _ _ _ _ _ _ (proj1 HA) Hs G G' E)).
Qed.

Lemma cgsem_tm_conv phi Gamma P a k t u A B :
  cgsem_tm_eq phi Gamma P a k t u A -> cgsem_ty_eq phi Gamma P a k A B ->
  cgsem_tm_eq phi Gamma P a k t u B.
Proof.
  intros (HA & H) HB; split; [exact (cgsem_ty_trans _ _ _ _ _ _ _ _ (cgsem_ty_sym _ _ _ _ _ _ _ HB) HB) |].
  intros delta tau rho tau' rho' Hs G G' E; destruct HB as (HG & l & Hl).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G
    (Hl _ _ _ _ _ Hs G G (cgsub_refl_l _ _ _ _ _ _ _ _ _ _ HG Hs G G' E)))).
  exact (H _ _ _ _ _ Hs G G' E).
Qed.

(** * Stronger hypotheses *)

Lemma cgsem_ty_le psi phi Gamma P a k A B :
  CartesianInterval_Conj.Stability.cof_le psi phi -> cgsem_ty_eq phi Gamma P a k A B ->
  cgsem_ty_eq psi Gamma P a k A B.
Proof.
  intros Hle (HG & l & H); split; [exact (csem_ctx_le _ _ _ Hle HG) |].
  exists l; intros delta tau rho tau' rho' Hs; exact (H _ _ _ _ _ (csat_cof_le _ _ _ Hle Hs)).
Qed.

Lemma cgsem_tm_le psi phi Gamma P a k t u A :
  CartesianInterval_Conj.Stability.cof_le psi phi -> cgsem_tm_eq phi Gamma P a k t u A ->
  cgsem_tm_eq psi Gamma P a k t u A.
Proof.
  intros Hle (HA & H); split; [exact (cgsem_ty_le _ _ _ _ _ _ _ _ Hle HA) |].
  intros delta tau rho tau' rho' Hs; exact (H _ _ _ _ _ (csat_cof_le _ _ _ Hle Hs)).
Qed.
