(** Inversion of C4's valid types by the head of their normal types,
    under no cofibration hypotheses: a valid type that reads as a
    normal type ([nbety], NfOf.v) equals a type with the premises of
    the rule of that normal type's head (NfOfInv.v's [nfty_root]), and
    one that reads as a Π, Σ or path type equals a type of that former
    whose parts read as the normal type's parts; conversely, a type
    equal to a Π, Σ or path type reads as one. So the head of a type
    is read off its normal type, which a search over fuels finds, as
    Decision.v finds it, with no inversion of type equality, which C4
    lacks, and with the parts known to exist. Part (e3c0) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, from NfOfInv.v's [nfty_of_inv] and
    Injectivity.v's readings of the type formers, after C4-SNe's
    Checker.v (CartesianUniverses_SNe), which reads the type of a path
    application's function through its normal type.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import Presupposition NfOfNbe NfOfInv Soundness Injectivity.
Import ListNotations.

(** * Inversion by the normal type *)

Theorem nbety_root Gamma T N : wf_ty [] Gamma T -> nbety Gamma T N ->
  exists C0, nfty_root Gamma C0 N /\ ty_eq [] Gamma C0 T.
Proof.
  intros HT R; destruct (nfty_of_normty _ _ HT) as (N' & R' & H).
  rewrite (nbety_fun _ _ _ _ R' R) in H; exact (nfty_of_inv _ _ _ H).
Qed.

Theorem nbety_pi_inv Gamma T NA NB : wf_ty [] Gamma T -> nbety Gamma T (TPi NA NB) ->
  exists A B, ty_eq [] Gamma T (TPi A B) /\ nbety Gamma A NA /\ nbety (A :: Gamma) B NB.
Proof.
  intros HT R; destruct (nbety_root _ _ _ HT R) as (C0 & (A & B & -> & _ & _) & E).
  exists A, B; split; [exact (TE_sym _ _ _ _ E) |].
  destruct (wf_pi_inv _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E))) as [HA HB].
  destruct (nfty_of_normty _ _ HA) as (NA' & RA & _), (nfty_of_normty _ _ HB) as (NB' & RB & _).
  pose proof (nbety_unique _ _ _ _ _ E (nbety_pi _ _ _ _ _ RA RB) R) as N; injection N as -> ->.
  exact (conj RA RB).
Qed.

Theorem nbety_sigma_inv Gamma T NA NB : wf_ty [] Gamma T -> nbety Gamma T (TSigma NA NB) ->
  exists A B, ty_eq [] Gamma T (TSigma A B) /\ nbety Gamma A NA /\ nbety (A :: Gamma) B NB.
Proof.
  intros HT R; destruct (nbety_root _ _ _ HT R) as (C0 & (A & B & -> & _ & _) & E).
  exists A, B; split; [exact (TE_sym _ _ _ _ E) |].
  destruct (wf_sigma_inv _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E))) as [HA HB].
  destruct (nfty_of_normty _ _ HA) as (NA' & RA & _), (nfty_of_normty _ _ HB) as (NB' & RB & _).
  pose proof (nbety_unique _ _ _ _ _ E (nbety_sigma _ _ _ _ _ RA RB) R) as N; injection N as -> ->.
  exact (conj RA RB).
Qed.

(** A path type's ends are related by [nf_of] to the normal type's. *)
Theorem nbety_path_inv Gamma T NA n0 n1 : wf_ty [] Gamma T -> nbety Gamma T (TPath NA n0 n1) ->
  exists A a0 a1, ty_eq [] Gamma T (TPath A a0 a1) /\ nbety (dshift_ctx Gamma) A NA /\
    nf_of Gamma (ty_dsubst1 d0 A) a0 n0 /\ nf_of Gamma (ty_dsubst1 d1 A) a1 n1.
Proof.
  intros HT R; destruct (nbety_root _ _ _ HT R) as (C0 & (A & a0 & a1 & -> & _ & N0 & N1) & E).
  exists A, a0, a1; split; [exact (TE_sym _ _ _ _ E) | split; [| exact (conj N0 N1)]].
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as HP.
  destruct (nfty_of_normty _ _ HP) as (N & RP & _).
  rewrite (nbety_unique _ _ _ _ _ E RP R) in RP.
  destruct (nbety_line _ _ _ _ _ HP RP) as (NA' & m0 & m1 & EN & RA); injection EN as -> _ _.
  exact RA.
Qed.

(** * The head of a type equal to a former *)

Theorem nbety_pi_head Gamma T A B N : ty_eq [] Gamma T (TPi A B) -> nbety Gamma T N ->
  exists NA NB, N = TPi NA NB /\ nbety Gamma A NA /\ nbety (A :: Gamma) B NB.
Proof.
  intros E R; destruct (wf_pi_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [HA HB].
  destruct (nfty_of_normty _ _ HA) as (NA & RA & _), (nfty_of_normty _ _ HB) as (NB & RB & _).
  exists NA, NB; split; [| exact (conj RA RB)].
  exact (nbety_unique _ _ _ _ _ E R (nbety_pi _ _ _ _ _ RA RB)).
Qed.

Theorem nbety_sigma_head Gamma T A B N : ty_eq [] Gamma T (TSigma A B) -> nbety Gamma T N ->
  exists NA NB, N = TSigma NA NB /\ nbety Gamma A NA /\ nbety (A :: Gamma) B NB.
Proof.
  intros E R; destruct (wf_sigma_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [HA HB].
  destruct (nfty_of_normty _ _ HA) as (NA & RA & _), (nfty_of_normty _ _ HB) as (NB & RB & _).
  exists NA, NB; split; [| exact (conj RA RB)].
  exact (nbety_unique _ _ _ _ _ E R (nbety_sigma _ _ _ _ _ RA RB)).
Qed.

Theorem nbety_path_head Gamma T A a0 a1 N : ty_eq [] Gamma T (TPath A a0 a1) -> nbety Gamma T N ->
  exists NA n0 n1, N = TPath NA n0 n1 /\ nbety (dshift_ctx Gamma) A NA.
Proof.
  intros E R; pose proof (proj2 (ty_eq_wf_ty _ _ _ _ E)) as HP.
  destruct (nfty_of_normty _ _ HP) as (N' & RP & _).
  rewrite <- (nbety_unique _ _ _ _ _ E R RP) in RP.
  exact (nbety_line _ _ _ _ _ HP RP).
Qed.

(** * Examples *)

(** A valid type that reads as [bool] equals [bool]. *)
Example nbety_bool_inv Gamma T : wf_ty [] Gamma T -> nbety Gamma T TBool -> ty_eq [] Gamma T TBool.
Proof.
  intros HT R; destruct (nbety_root _ _ _ HT R) as (C0 & (-> & _) & E); exact (TE_sym _ _ _ _ E).
Qed.
