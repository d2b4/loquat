(** The motive of C5's completeness model at sums: the statements at a
    sum ([cstat]) from the statements at its parts under every renaming
    and stage. Readback at a second derivation from the sum takes the
    derivation's premises by inversion at its right closure's head, and
    the parts' readbacks there under the identity renaming and stage. A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeStatPi.v
    (CartesianUniverses), its motive at [Σ], whose header gives the
    sources. Departure: C4 has no sums. A sum's premises are all under
    a renaming and a stage, so the motive at a sum asks the motive at
    its parts there only.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbePerCof NbeSumGlue.
From Loquat.CartesianTarget Require Export NbeStat.

Section StatSum.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

Lemma cstat_sum A B rho delta A' B' rho' delta' (RA RB : (nat -> nat) -> stage -> crel) R :
  cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  (forall xi sigma,
     teq_ l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       B' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RB xi sigma)) ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall xi sigma, sum_at (RA xi sigma) (RB xi sigma)
       (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
    forall d xi sigma tau m A1 B1 rho1 delta1 e, d = c \/ d = c' ->
      d m sigma = RNe (TSum A1 B1) rho1 delta1 e -> forall e', nterm e' ->
      RA xi (dcomp tau sigma) (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
        (creflect A1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) e') /\
      RB xi (dcomp tau sigma) (creflect B (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
        (creflect B1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) e')) ->
  (forall xi sigma, cstat l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  (forall xi sigma, cstat l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RB xi sigma)) ->
  cstat l U (TSum A B) rho delta R.
Proof.
  intros Gr Gr' DA DB HR SA SB.
  assert (FA : forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma))
    by (intros xi sigma; exact (proj1 (SA xi sigma))).
  assert (FB : forall xi sigma, crefl_at l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RB xi sigma))
    by (intros xi sigma; exact (proj1 (SB xi sigma))).
  assert (GA : forall xi sigma, cglue_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma))
    by (intros xi sigma; exact (proj1 (proj2 (SA xi sigma)))).
  assert (GB : forall xi sigma, cglue_at l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RB xi sigma))
    by (intros xi sigma; exact (proj1 (proj2 (SB xi sigma)))).
  split; [exact (crefl_sum l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ RA RB R Gr Gr' DA DB HR FA FB) |].
  split; [exact (cglue_sum l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ RA RB R Gr Gr' DA DB HR FA FB GA GB) |].
  split; [exact (cdef_sum RA RB R _ HR) |].
  apply (crb_every_head l U U_creg); [exact I |]; intros Y rY dY RY D G Hh.
  destruct (teq_sum_head l U _ _ _ _ _ _ _ _ D Hh) as (A2 & B2 & ->).
  destruct (teq_sum_inv l U _ _ _ _ _ _ _ _ _ D) as (RA2 & RB2 & DA2 & DB2 & HR2).
  assert (Gy : cereg (cenv_ren (fun n => n) (cenv_shift dvar rY))) by (apply cereg_ren, cereg_shift, G).
  destruct (proj2 (proj2 (proj2 (SA (fun n => n) dvar))) _ _ _ _ (DA2 (fun n => n) dvar) Gy) as (BA & TA).
  destruct (proj2 (proj2 (proj2 (SB (fun n => n) dvar))) _ _ _ _ (DB2 (fun n => n) dvar) Gy) as (BB & TB).
  split; [exact (crb_sum RA2 RB2 RY _ HR2 _ _ _ _ _ _ _ _ Gr G BA BB) | exact (crbty_sum _ _ _ _ _ _ _ _ Gr G TA TB)].
Qed.

End StatSum.
