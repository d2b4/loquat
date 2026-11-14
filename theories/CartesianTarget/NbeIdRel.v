(** Derivations at identity types in C5's completeness model, read by
    inversion: a closure equal to an identity type at its head is one,
    and a derivation between identity types gives the premises of
    [teq_id]. The neutral clause is NbeIdClause.v's. A part of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following NbeSumRel.v, its inversions at sums,
    after C4's NbeSigmaRel.v (CartesianUniverses), whose header gives
    the sources. Departure: C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Export NbeSigmaClause.

Section Id.

Variables (l : nat) (U : nat -> crel).

(** * Derivations at identity types *)

Lemma rcof_reflect_id A a0 a1 rho delta e : cenv_mono rho ->
  rcof (fun m => reflect m (TId A a0 a1) (cat rho m) delta e)
    (fun m => RNe (TId A a0 a1) (cat rho m) delta e).
Proof.
  intros M; split; intros m.
  - exists m; destruct m; [exact I | apply rle_refl].
  - exists (S m); apply rle_ne; [intros k; apply M; lia | apply seq_refl].
Qed.

(** A closure equal to an identity type at its head is one. *)
Lemma teq_id_head A a0 a1 rho delta A2 rho2 delta2 R :
  teq_ l U (TId A a0 a1) rho delta A2 rho2 delta2 R -> lhead A2 rho2 delta2 ->
  exists A1 b0 b1, A2 = TId A1 b0 b1.
Proof.
  intros H Hl; inversion H; subst.
  - do 3 eexists; reflexivity.
  - unfold lhead in Hl; congruence.
  - match goal with
    | Hc : ccodes _ |- _ =>
        destruct (proj1 Hc) as (A3 & delta3 & Hc0); destruct (Hl _ _ Hc0)
    end.
Qed.

(** A derivation between identity types relates their underlying types
    and path types, under every renaming and stage, and its relation is
    the one [teq_id] gives. *)
Lemma teq_id_inv A a0 a1 rho delta A1 b0 b1 rho1 delta1 R :
  teq_ l U (TId A a0 a1) rho delta (TId A1 b0 b1) rho1 delta1 R ->
  exists RA RP : (nat -> nat) -> stage -> crel,
    (forall xi sigma,
       teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         A1 (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1) (RA xi sigma)) /\
    (forall xi sigma,
       teq_ l U (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         (TPath (ty_dshift A1) b0 b1) (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1)
         (RP xi sigma)) /\
    releq R (fun c c' => creg c /\ creg c' /\
      (forall xi sigma, id_at (RP xi sigma)
         (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
      (forall d xi sigma cf, d = c \/ d = c' -> cidp (comp_shift sigma d) cf ->
        forall s r, sat s cf ->
        RA xi (dcomp s sigma) (cpapp (cidpath (cren xi (comp_shift (dcomp s sigma) d))) r)
          (ceval a0 (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) delta))) /\
      forall d xi sigma tau m A2 a02 a12 rho2 delta2 e, d = c \/ d = c' ->
        d m sigma = RNe (TId A2 a02 a12) rho2 delta2 e ->
        RA xi (dcomp tau sigma) (ceval a02 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2))
          (ceval a0 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
        RA xi (dcomp tau sigma) (ceval a12 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2))
          (ceval a1 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
        forall e', nterm e' ->
        RA xi (dcomp tau sigma) (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
          (creflect A2 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e')) /\
    (forall xi sigma,
       RA xi sigma (ceval a0 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
         (ceval b0 (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1))) /\
    (forall xi sigma,
       RA xi sigma (ceval a1 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
         (ceval b1 (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1))).
Proof.
  intros D; inversion D; subst; do 2 eexists; split; [| split; [| split; [| split]]]; eassumption.
Qed.

End Id.
