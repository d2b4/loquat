(** The Kan predicate of C5's completeness model at a Σ type, against
    every right side, given it at the parts ([csigma_parts]) at the
    closure and at each instance at the identity stage
    ([ckan_at_sigma_parts_any]). The right side is Kan as its head along
    the line (NbeKanGlueOn.v's [ckan_at_head_r]). At a Σ type it is
    [ckan_at_sigma]. At a decoding it is NbeKanElNe.v's [ckan_at_el_any]
    with the sides swapped, each code read, at its head, being a Σ type
    ([teq_sigma_chead]). Another head relates to no Σ type
    ([ckan_at_sigma_off_l]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanSigmaAny.v
    (CartesianUniverses), whose header gives the sources. Departure:
    NbeStageCases.v's [decide_call_generic] for C1a's.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeKanPiAny.
From Loquat.CartesianTarget Require Import NbeKanElNe NbeCanon NbeKanSelf NbeRegularRead.
Import ListNotations.

(** * Parts against every right side *)

(** What [ckan_at_sigma] asks of a first part and a family, against every
    right side. *)
Definition csigma_parts (l : nat) (A B : ty) (rho : cenv) (delta : stage) : Prop :=
  (forall A1 E1, cereg E1 -> ckan_at l A A1 rho E1 delta) /\
  (forall sigma y A1 E1, cereg E1 ->
     ckan_at l (ty_dsubst (dup dshift) A) A1 (cenv_shift sigma rho) E1 (dscons y (dcomp sigma delta))) /\
  (forall u, (forall sigma x,
       cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
         (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
         (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))) ->
     forall B1 E1, cereg E1 -> ckan_at l (ty_subst1 u B) B1 rho E1 delta).

(** * Two Σ types *)

Theorem ckan_at_sigma_parts l A B A1 B1 rho rho' delta : cereg rho -> cereg rho' ->
  csigma_parts l A B rho delta -> ckan_at l (TSigma A B) (TSigma A1 B1) rho rho' delta.
Proof.
  intros G G' (K1 & Kf & K2); apply (ckan_at_sigma l); [exact G | exact G' | exact (K1 _ _ G') | |].
  - intros sigma y; apply Kf, cereg_shift, G'.
  - intros u0 u0' Hu; apply (K2 u0); [| exact G'].
    intros s x; exact (cper_refl _ _ _ _ _ (cereg_shift s _ G) (Hu s x)).
Qed.

(** * Another head *)

Lemma ckan_at_sigma_off_l l A' A B rho rho' delta :
  match A' with
  | TSigma _ _ | TEl _ => False
  | TGlue c _ _ _ => decide [] (csubst delta (call c)) = false
  | _ => True
  end ->
  ckan_at l (TSigma A B) A' rho rho' delta.
Proof.
  intros HA0 r r1 r' r1' a a' t t' b b' Er Er' Ea HA; exfalso.
  destruct (HA dshift (dvar 0)) as (R & D).
  destruct A'; try contradiction; try (rewrite NbeStageCases.decide_call_generic in HA0); inversion D; subst; congruence.
Qed.

(** * Against every right side *)

Section SigmaAny.

Variables (l : nat) (A B : ty) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho') (KP : csigma_parts l A B rho delta)
  (KI : forall sigma, csigma_parts l (ty_dsubst (dup (dcomp sigma delta)) A) (ty_dsubst (dup (dcomp sigma delta)) B)
     (cenv_shift sigma rho) dvar).

Lemma ckan_at_sigma_el_r c : ckan_at l (TSigma A B) (TEl c) rho rho' delta.
Proof.
  apply (ckan_at_sym _ _ _ _ _ _ G' G), (ckan_at_el_any _ _ _ _ _ _ G' G).
  intros r r1 r2 r3 c1 c2 t t' b b' P sigma A1 d1 Hc.
  pose proof (cereg_shift sigma _ G) as Gs.
  pose proof (cereg_shift sigma _ G') as Gs'.
  pose proof (cereg_shift dshift _ Gs') as Gg'.
  assert (GE : cereg (el_env c t b (cenv_shift sigma rho') (dcomp sigma delta) A1 d1)).
  { apply cereg_abs_env; [apply creg_eval, Gs' | apply creg_cvtube, creg_eval, Gg' |].
    apply cereg_code, creg_eval, Gg'. }
  destruct (ckan_prem_el_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hc) as (Hh & R & D2).
  destruct (teq_sigma_chead _ _ _ _ _ _ _ _ _ _ Hh D2) as (A2 & B2 & ->).
  apply (ckan_at_sym _ _ _ _ _ _ Gs GE); cbn [ty_dsubst ty_abs].
  exact (ckan_at_sigma_parts _ _ _ _ _ _ _ _ Gs GE (KI sigma)).
Qed.

Theorem ckan_at_sigma_parts_any A' : ckan_at l (TSigma A B) A' rho rho' delta.
Proof.
  apply (ckan_at_head_r _ _ _ _ _ _ G G').
  destruct (ty_head_line A' delta) eqn:Eh;
    try (apply ckan_at_sigma_off_l; exact I).
  - exact (ckan_at_sigma_parts _ _ _ _ _ _ _ _ G G' KP).
  - apply ckan_at_sigma_off_l; exact (ty_head_line_off _ _ _ _ _ _ Eh).
  - apply ckan_at_sigma_el_r.
Qed.

End SigmaAny.

(** * Examples *)

(** A Σ type of decodings of [bool]'s code is Kan against [bool], to which
    it is not related. *)
Example ckan_at_sigma_bool_off l u w rho rho' delta : ckan_at l (TSigma (TEl u) (TEl w)) TBool rho rho' delta.
Proof. apply ckan_at_sigma_off_l; exact I. Qed.
