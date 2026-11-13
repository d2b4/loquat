(** The Kan predicate of C5's completeness model at a Π type, against
    every right side, given it at the domain and the family
    ([cpi_parts]) at the closure and at each instance at the identity
    stage ([ckan_at_pi_parts_any]). The right side is Kan as its head
    along the line (NbeKanGlueOn.v's [ckan_at_head_r]). At a Π type it
    is [ckan_at_pi]. At a decoding it is NbeKanElNe.v's [ckan_at_el_any]
    with the sides swapped, each code read, at its head, being a Π type
    ([teq_pi_chead]). Another head relates to no Π type
    ([ckan_at_pi_off_l]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanPiAny.v
    (CartesianUniverses), whose header gives the sources. Departure:
    NbeStageCases.v's [decide_call_generic] for C1a's.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeKanGlueAny.
From Loquat.CartesianTarget Require Import NbeKanPi NbeKanElNe NbeCanon NbeKanSelf NbeRegularRead.
Import ListNotations.

(** * Parts against every right side *)

(** What [ckan_at_pi] asks of a domain and a family, against every right
    side. *)
Definition cpi_parts (l : nat) (A B : ty) (rho : cenv) (delta : stage) : Prop :=
  (forall xi sigma z e, cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma (dscons z delta)) e e ->
     forall s x A1 E1, cereg E1 ->
     ckan_at l (ty_dsubst (dup dshift) (ty_ren S A)) A1
       (cenv_shift s (ccons e (cenv_ren xi (cenv_shift sigma rho)))) E1
       (dscons x (dcomp s (dcomp sigma delta)))) /\
  (forall xi sigma z e, cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma (dscons z delta)) e e ->
     forall u,
     (forall s x,
        let E := cenv_shift s (ccons e (cenv_ren xi (cenv_shift sigma rho))) in
        let D := dscons x (dcomp s (dcomp sigma delta)) in
        cper (ty_ren S A) E D (ceval u E D) (ceval u E D)) ->
     forall B1 E1, cereg E1 ->
     ckan_at l (ty_subst (scons u (fun n => var (S n))) B) B1
       (ccons e (cenv_ren xi (cenv_shift sigma rho))) E1 (dcomp sigma delta)).

(** * Two Π types *)

Theorem ckan_at_pi_parts l A B A1 B1 rho rho' delta : cereg rho -> cereg rho' ->
  cpi_parts l A B rho delta -> ckan_at l (TPi A B) (TPi A1 B1) rho rho' delta.
Proof.
  intros G G' (KA & KB); apply (ckan_at_pi l); [exact G | exact G' | |];
    intros xi sigma z e e' He; destruct (cper_reg _ _ _ _ _ He) as (R & R');
    assert (GX : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G);
    assert (GX' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, G');
    pose proof (cper_refl _ _ _ _ _ GX He) as Hs.
  - intros s x; apply (KA xi sigma z e Hs); apply cereg_shift, cereg_ccons; assumption.
  - intros u0 u0' Hu; apply (KB xi sigma z e Hs); [| apply cereg_ccons; assumption].
    intros s x; exact (cper_refl _ _ _ _ _ (cereg_shift s _ (cereg_ccons _ _ R GX)) (Hu s x)).
Qed.

(** * Another head *)

Lemma ckan_at_pi_off_l l A' A B rho rho' delta :
  match A' with
  | TPi _ _ | TEl _ => False
  | TGlue c _ _ _ => decide [] (csubst delta (call c)) = false
  | _ => True
  end ->
  ckan_at l (TPi A B) A' rho rho' delta.
Proof.
  intros HA0 r r1 r' r1' a a' t t' b b' Er Er' Ea HA; exfalso.
  destruct (HA dshift (dvar 0)) as (R & D).
  destruct A'; try contradiction; try (rewrite NbeStageCases.decide_call_generic in HA0); inversion D; subst; congruence.
Qed.

(** * Against every right side *)

Section PiAny.

Variables (l : nat) (A B : ty) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho') (KP : cpi_parts l A B rho delta)
  (KI : forall sigma, cpi_parts l (ty_dsubst (dup (dcomp sigma delta)) A) (ty_dsubst (dup (dcomp sigma delta)) B)
     (cenv_shift sigma rho) dvar).

Lemma ckan_at_pi_el_r c : ckan_at l (TPi A B) (TEl c) rho rho' delta.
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
  destruct (teq_pi_chead _ _ _ _ _ _ _ _ _ _ Hh D2) as (A2 & B2 & ->).
  apply (ckan_at_sym _ _ _ _ _ _ Gs GE); cbn [ty_dsubst ty_abs].
  exact (ckan_at_pi_parts _ _ _ _ _ _ _ _ Gs GE (KI sigma)).
Qed.

Theorem ckan_at_pi_parts_any A' : ckan_at l (TPi A B) A' rho rho' delta.
Proof.
  apply (ckan_at_head_r _ _ _ _ _ _ G G').
  destruct (ty_head_line A' delta) eqn:Eh;
    try (apply ckan_at_pi_off_l; exact I).
  - exact (ckan_at_pi_parts _ _ _ _ _ _ _ _ G G' KP).
  - apply ckan_at_pi_off_l; exact (ty_head_line_off _ _ _ _ _ _ Eh).
  - apply ckan_at_pi_el_r.
Qed.

End PiAny.

(** * Examples *)

(** A Π type of decodings of [bool]'s code is Kan against [bool], to which
    it is not related. *)
Example ckan_at_pi_bool_off l u w rho rho' delta : ckan_at l (TPi (TEl u) (TEl w)) TBool rho rho' delta.
Proof. apply ckan_at_pi_off_l; exact I. Qed.
