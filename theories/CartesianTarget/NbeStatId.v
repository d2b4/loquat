(** The motive of C5's completeness model at identity types: the
    statements at an identity type ([cstat]) from the statements at its
    underlying type and its path type under every renaming and stage.
    Readback at a second derivation from the identity type takes the
    derivation's premises by inversion at its right closure's head, and
    the readbacks at the underlying and path types there under the
    identity renaming and stage. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following NbeStatSum.v, the motive at sums,
    after C4's NbeStatPi.v (CartesianUniverses), whose header gives the
    sources. Departure: C4 has no identity types. The motive at an
    identity type asks the motive at the path type too, whose relation
    relates the paths of pairs.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbePerCof NbeIdGlue.
From Loquat.CartesianTarget Require Export NbeStat.

Section StatId.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

Lemma cstat_id A a0 a1 rho delta A' a0' a1' rho' delta' (RA RP : (nat -> nat) -> stage -> crel) R :
  cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  (forall xi sigma,
     teq_ l U (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       (TPath (ty_dshift A') a0' a1') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')
       (RP xi sigma)) ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall xi sigma, id_at (RP xi sigma)
       (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
    (forall d xi sigma cf, d = c \/ d = c' -> cidp (comp_shift sigma d) cf ->
      forall s r, sat s cf ->
      RA xi (dcomp s sigma) (cpapp (cidpath (cren xi (comp_shift (dcomp s sigma) d))) r)
        (ceval a0 (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) delta))) /\
    forall d xi sigma tau m A1 b0 b1 rho1 delta1 e, d = c \/ d = c' ->
      d m sigma = RNe (TId A1 b0 b1) rho1 delta1 e ->
      RA xi (dcomp tau sigma) (ceval b0 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1))
        (ceval a0 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
      RA xi (dcomp tau sigma) (ceval b1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1))
        (ceval a1 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
      forall e', nterm e' ->
      RA xi (dcomp tau sigma) (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
        (creflect A1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) e')) ->
  (forall xi sigma,
     RA xi sigma (ceval a0 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
       (ceval a0' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta'))) ->
  (forall xi sigma, cstat l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  (forall xi sigma,
     cstat l U (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       (RP xi sigma)) ->
  cstat l U (TId A a0 a1) rho delta R.
Proof.
  intros Gr Gr' DA DP HR E0 SA SP.
  assert (FA : forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma))
    by (intros xi sigma; exact (proj1 (SA xi sigma))).
  assert (GA : forall xi sigma, cglue_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma))
    by (intros xi sigma; exact (proj1 (proj2 (SA xi sigma)))).
  assert (GP : forall xi sigma,
    cglue_at l U (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RP xi sigma))
    by (intros xi sigma; exact (proj1 (proj2 (SP xi sigma)))).
  split; [exact (crefl_id l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ _ _ RA RP R Gr Gr' DA DP HR FA) |].
  split; [exact (cglue_id l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ _ _ RA RP R Gr Gr' DA DP HR E0 FA GA GP) |].
  split; [exact (cdef_id RP R _ HR) |].
  apply (crb_every_head l U U_creg); [exact I |]; intros Y rY dY RY D G Hh.
  destruct (teq_id_head l U _ _ _ _ _ _ _ _ _ D Hh) as (A2 & b0 & b1 & ->).
  destruct (teq_id_inv l U _ _ _ _ _ _ _ _ _ _ _ D) as (RA2 & RP2 & DA2 & DP2 & HR2 & E02 & E12).
  assert (Gy : cereg (cenv_ren (fun n => n) (cenv_shift dvar rY))) by (apply cereg_ren, cereg_shift, G).
  destruct (proj2 (proj2 (proj2 (SA (fun n => n) dvar))) _ _ _ _ (DA2 (fun n => n) dvar) Gy) as (BA & TA).
  destruct (proj2 (proj2 (proj2 (SP (fun n => n) dvar))) _ _ _ _ (DP2 (fun n => n) dvar) Gy) as (BP & _).
  split; [exact (crb_id RP2 RY _ HR2 _ _ _ _ _ _ _ _ _ _ Gr G BP)
         | exact (crbty_id _ _ _ _ _ _ _ _ _ _ _ Gr G TA (E02 _ _) (E12 _ _) BA)].
Qed.

End StatId.
