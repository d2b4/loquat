(** The agreement of C4's gluing family (GluingAgree.v) at the clauses of Π
    and Σ types, from the agreement at their parts. Part (n4c3) of C4's
    Norm (docs/plans/c4-norm.md).

    Source: Written here, for the clauses of GluingClauses.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingAgree,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeSemDsubst,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianUniverses Require Export GluingAgree.
From Loquat.CartesianUniverses Require Import NbeCperStat NbeCtx NbeRegular NbeSemDsubst.
Import ListNotations.

(** An argument at a stage of a closure's family, shifted, is one at every
    later stage. *)
Lemma cper_later A rho delta xi sigma tau x : cereg rho ->
  cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x ->
  cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
    (comp_shift tau x) (comp_shift tau x).
Proof.
  intros Gr H; assert (Rr := cereg_ren xi _ (cereg_shift sigma _ Gr)).
  refine (cper_eenv _ _ _ _ _ _ _ (cereg_shift tau _ Rr) (cereg_ren _ _ (cereg_shift _ _ Gr)) _ _
            (cper_shift _ _ _ _ _ tau Rr H)).
  - exact (ceenv_ren xi _ _ (ceenv_shift_comp tau sigma rho Gr)).
  - exact (seq_sym _ _ (dcomp_assoc _ _ _)).
Qed.

Section Pairs.
  Variables (A A' : ty) (rho rho' : cenv) (delta delta' : stage)
    (PA PA' : (nat -> nat) -> stage -> gtype) (EA EA' : (nat -> nat) -> stage -> gterm)
    (PB PB' : (nat -> nat) -> stage -> comp -> gtype) (EB EB' : (nat -> nat) -> stage -> comp -> gterm)
    (RA : (nat -> nat) -> stage -> crel) (RB : (nat -> nat) -> stage -> comp -> comp -> crel).
  Hypothesis Gr : cereg rho.
  Hypothesis CL : forall xi s x, RA xi s x x <-> cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x.
  Hypothesis CR : forall xi s x, RA xi s x x <-> cper A' (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') x x.
  Hypothesis SA : forall xi s, gagree (RA xi s) (PA xi s) (EA xi s) (PA' xi s) (EA' xi s).
  Hypothesis SB : forall xi s a a', RA xi s a a' ->
    gagree (RB xi s a a') (PB xi s a) (EB xi s a) (PB' xi s a') (EB' xi s a').

  Lemma gout_agree xi sigma Delta T b x : RA xi sigma x x ->
    (gout EA xi sigma Delta T b x <-> gout EA' xi sigma Delta T b x).
  Proof.
    intros Hx.
    assert (Hl : forall tau, RA xi (dcomp tau sigma) (comp_shift tau x) (comp_shift tau x))
      by (intros tau; apply CL, cper_later; [exact Gr | apply CL, Hx]).
    split; intros H tau.
    - exact (proj1 (proj2 (SA _ _) _ _ _ _ _ (Hl tau)) (H tau)).
    - exact (proj2 (proj2 (SA _ _) _ _ _ _ _ (Hl tau)) (H tau)).
  Qed.

  Lemma gfam_agree Gamma T1 T2 :
    gfam A rho delta PA EA PB Gamma T1 T2 <-> gfam A' rho' delta' PA' EA' PB' Gamma T1 T2.
  Proof.
    split; intros H sigma xi Delta Hxi HD; destruct (H sigma xi Delta Hxi HD) as [H1 H2]; split.
    - exact (proj1 (proj1 (SA _ _) _ _) H1).
    - intros b x Hx Hb; assert (Rx : RA xi sigma x x) by (apply CR, Hx).
      exact (proj1 (proj1 (SB _ _ _ _ Rx) _ _)
               (H2 b x (proj1 (CL _ _ _) Rx) (proj2 (gout_agree _ _ _ _ _ _ Rx) Hb))).
    - exact (proj2 (proj1 (SA _ _) _ _) H1).
    - intros b x Hx Hb; assert (Rx : RA xi sigma x x) by (apply CL, Hx).
      exact (proj2 (proj1 (SB _ _ _ _ Rx) _ _)
               (H2 b x (proj1 (CR _ _ _) Rx) (proj1 (gout_agree _ _ _ _ _ _ Rx) Hb))).
  Qed.

  Lemma gpair_agree K C C' : gty_same (tyof C rho delta) (tyof C' rho' delta') ->
    gty_same (gpair_ty K A rho delta PA EA PB C) (gpair_ty K A' rho' delta' PA' EA' PB' C').
  Proof.
    intros St Gamma T; split; intros (Ht & T1 & T2 & E1 & Hf).
    - split; [exact (proj1 (St _ _) Ht) |]; exists T1, T2; exact (conj E1 (proj1 (gfam_agree _ _ _) Hf)).
    - split; [exact (proj2 (St _ _) Ht) |]; exists T1, T2; exact (conj E1 (proj2 (gfam_agree _ _ _) Hf)).
  Qed.

  (** At Π: applications of related computations to an argument agree. *)
  Lemma gpi_agree B B' Gamma T u c c' :
    gty_same (tyof (TPi A B) rho delta) (tyof (TPi A' B') rho' delta') -> creg c -> creg c' ->
    (forall xi x, RA xi dvar x x -> forall Delta X t, EB xi dvar x Delta X t (capp (cren xi c) x) <->
       EB' xi dvar x Delta X t (capp (cren xi c') x)) ->
    gpi_tm A B rho delta PA EA PB EB Gamma T u c <-> gpi_tm A' B' rho' delta' PA' EA' PB' EB' Gamma T u c'.
  Proof.
    intros St Rc Rc' Hap; split; intros (Hb0 & T1 & T2 & E1 & Hf & H).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ St Rc' Hb0) |]; exists T1, T2.
      split; [exact E1 | split; [exact (proj1 (gfam_agree _ _ _) Hf) |]].
      intros xi Delta Hxi HD b x Hx Hb; assert (Rx : RA xi dvar x x) by (apply CR, Hx).
      apply (proj1 (Hap _ _ Rx _ _ _)), (H xi Delta Hxi HD b x (proj1 (CL _ _ _) Rx)).
      exact (proj2 (gout_agree _ _ _ _ _ _ Rx) Hb).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ St) Rc Hb0) |]; exists T1, T2.
      split; [exact E1 | split; [exact (proj2 (gfam_agree _ _ _) Hf) |]].
      intros xi Delta Hxi HD b x Hx Hb; assert (Rx : RA xi dvar x x) by (apply CL, Hx).
      apply (proj2 (Hap _ _ Rx _ _ _)), (H xi Delta Hxi HD b x (proj1 (CR _ _ _) Rx)).
      exact (proj1 (gout_agree _ _ _ _ _ _ Rx) Hb).
  Qed.

  (** At Σ: the guards hold of both sides, and the projections are
      related. *)
  Lemma gsigma_agree B B' Gamma T u c c' :
    gty_same (tyof (TSigma A B) rho delta) (tyof (TSigma A' B') rho' delta') -> creg c -> creg c' ->
    (forall xi, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) (cren xi (cfst c)) (cren xi (cfst c))) ->
    (forall xi, cper A' (cenv_ren xi (cenv_shift dvar rho')) (dcomp dvar delta') (cren xi (cfst c')) (cren xi (cfst c'))) ->
    RA (fun n => n) dvar (cfst c) (cfst c') ->
    RB (fun n => n) dvar (cfst c) (cfst c') (csnd c) (csnd c') ->
    gsigma_tm A B rho delta PA EA PB EB Gamma T u c <-> gsigma_tm A' B' rho' delta' PA' EA' PB' EB' Gamma T u c'.
  Proof.
    intros St Rc Rc' Gl Gl' Rf Rs; pose proof (proj2 (SB _ _ _ _ Rf)) as Sn; pose proof (proj2 (SA (fun n => n) dvar)) as Sf.
    split; intros (Hb0 & T1 & T2 & E1 & Hf & _ & H1 & H2).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ St Rc' Hb0) |]; exists T1, T2.
      split; [exact E1 | split; [exact (proj1 (gfam_agree _ _ _) Hf) | split; [exact Gl' | split]]].
      + exact (proj1 (Sf _ _ _ _ _ Rf) H1).
      + exact (proj1 (Sn _ _ _ _ _ Rs) H2).
    - split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ St) Rc Hb0) |]; exists T1, T2.
      split; [exact E1 | split; [exact (proj2 (gfam_agree _ _ _) Hf) | split; [exact Gl | split]]].
      + exact (proj2 (Sf _ _ _ _ _ Rf) H1).
      + exact (proj2 (Sn _ _ _ _ _ Rs) H2).
  Qed.
End Pairs.

(** * Examples *)

Example gout_of_self (EA : (nat -> nat) -> stage -> gterm) xi sigma Delta T b x :
  (forall tau, EA xi (dcomp tau sigma) (dctx tau Delta) (ty_dsubst tau T) (tm_dsubst tau b) (comp_shift tau x)) ->
  gout EA xi sigma Delta T b x.
Proof. exact (fun H => H). Qed.
