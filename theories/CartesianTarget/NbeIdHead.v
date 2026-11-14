(** The heads a computation glued at an identity type reads in C5's
    completeness model. Two computations have the same heads at an
    identity type ([cid_heads]) when, at the identity stage, each is a
    pair exactly when the other is, with cofibrations that hold at the
    same stages, and each reads a neutral exactly when the other reads
    it. Related computations at an identity type have the same heads,
    and so do computations whose readings are cofinal there or that read
    the same neutral. Where a computation agrees at each stage with one
    related to the shift of a fixed related computation, it has, at each
    renaming and stage, the same heads as the fixed one, and the heads
    it reads persist. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following NbeSumHead.v, the heads of a
    computation glued at a sum, after C4's NbeSigmaGlue.v
    (CartesianUniverses), whose header gives the sources. Departure: C4
    has no identity types. A pair's cofibration is kept only up to the
    stages where it holds, as [id_at] keeps it, so the heads compare
    cofibrations by those stages.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeRegularRead NbeRenSumId NbeShiftSumId NbeSumHead.
From Loquat.CartesianTarget Require Export NbeRbId.

(** * Computations with the same heads at an identity type *)

(** Cofibrations that hold at the same stages. *)
Definition cof_iff (a b : cof) : Prop := forall sigma, sat sigma a <-> sat sigma b.

Definition cid_heads (c d : comp) : Prop :=
  (forall cf, cidp c cf -> exists cf', cidp d cf' /\ cof_iff cf cf') /\
  (forall cf, cidp d cf -> exists cf', cidp c cf' /\ cof_iff cf' cf) /\
  (forall e, cneut c e <-> cneut d e).

Lemma cid_heads_trans c d d' : cid_heads c d -> cid_heads d d' -> cid_heads c d'.
Proof.
  intros (P & Q & N) (P' & Q' & N'); split; [| split].
  - intros cf X; destruct (P cf X) as (cf1 & X1 & E1); destruct (P' cf1 X1) as (cf2 & X2 & E2).
    exists cf2; split; [exact X2 | intros s; rewrite (E1 s); apply (E2 s)].
  - intros cf X; destruct (Q' cf X) as (cf1 & X1 & E1); destruct (Q cf1 X1) as (cf2 & X2 & E2).
    exists cf2; split; [exact X2 | intros s; rewrite (E2 s); apply (E1 s)].
  - intros e; rewrite N; apply N'.
Qed.

(** Computations that read the same neutral. *)
Lemma cid_heads_neut c d e : cmono c -> cmono d -> cneut c e -> cneut d e -> cid_heads c d.
Proof.
  intros Mc Md Nc Nd; split; [| split].
  - intros cf X; destruct (cidp_cneut c Mc cf e X Nc).
  - intros cf X; destruct (cidp_cneut d Md cf e X Nd).
  - intros e'; split; intros X;
      [rewrite <- (cneut_unique c Mc _ _ Nc X); exact Nd | rewrite <- (cneut_unique d Md _ _ Nd X); exact Nc].
Qed.

(** Computations related at an identity type. *)
Lemma id_at_heads RP c d : cmono c -> cmono d -> id_at RP c d -> cid_heads c d.
Proof.
  intros Mc Md (_ & _ & [(cf & cf' & L & L' & E & _) | (e & N & N')]);
    [| exact (cid_heads_neut _ _ _ Mc Md (cneut_id_cneut _ _ N) (cneut_id_cneut _ _ N'))].
  split; [| split].
  - intros cf0 X; rewrite (cidp_unique c Mc _ _ X L); exists cf'; split; [exact L' | exact E].
  - intros cf0 X; rewrite (cidp_unique d Md _ _ X L'); exists cf; split; [exact L | exact E].
  - intros e; split; intros X; [destruct (cidp_cneut c Mc _ _ L X) | destruct (cidp_cneut d Md _ _ L' X)].
Qed.

(** Computations whose readings at the identity stage are cofinal: a
    pair's cofibration is read alike by both. *)
Lemma cid_heads_rcof c d : rcof (fun m => c m dvar) (fun m => d m dvar) -> cid_heads c d.
Proof.
  intros (F & G).
  assert (Hp : forall cf c d, (forall m, exists m', rle (c m dvar) (d m' dvar)) -> cidp c cf -> cidp d cf).
  { intros cf c1 d1 K (m & p & H); destruct (K m) as (m' & L); rewrite H in L.
    destruct (ridpair_head_le rle_order _ _ _ L) as (p' & E); exists m', p'; exact E. }
  assert (Hn : forall e c d, (forall m, exists m', rle (c m dvar) (d m' dvar)) -> cneut c e -> cneut d e).
  { intros e c1 d1 K (m & A & rho & delta & H); destruct (K m) as (m' & L); rewrite H in L.
    destruct (rle_ne_inv _ _ _ _ _ L) as (rho' & delta' & E & _); exists m', A, rho', delta'; exact E. }
  split; [| split].
  - intros cf X; exists cf; split; [exact (Hp cf c d F X) | intros s; reflexivity].
  - intros cf X; exists cf; split; [exact (Hp cf d c G X) | intros s; reflexivity].
  - intros e; split; apply Hn; assumption.
Qed.

(** * The heads of a computation glued at an identity type *)

Section Glue.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_ext : forall j, j < l -> cext (U j).

Variables (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (A' : ty) (a0' a1' : tm) (rho' : cenv)
  (delta' : stage) (RP : (nat -> nat) -> stage -> crel) (c d : comp).

Hypothesis Gr : cereg rho.
Hypothesis Gr' : cereg rho'.
Hypothesis DP : forall xi sigma,
  teq_ l U (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    (TPath (ty_dshift A') a0' a1') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')
    (RP xi sigma).
Hypothesis Rc : creg c.
Hypothesis Rd : creg d.
Hypothesis Sd : forall xi sigma, id_at (RP xi sigma)
  (cren xi (comp_shift sigma d)) (cren xi (comp_shift sigma d)).
Hypothesis H : forall sigma, exists x R',
  teq_ l U (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta)
    (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) R' /\
  R' x (comp_shift sigma d) /\ cagree l U (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) c sigma x.

(** A computation related to the shift of [d] at a derivation of the
    shifted identity type to itself is related, at each renaming and at
    the identity stage, to the shift of [d] at the type's own relations. *)
Lemma glue_id_x sigma x R2 xi :
  teq_ l U (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta)
    (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) R2 ->
  R2 x (comp_shift sigma d) ->
  id_at (RP xi sigma) (cren xi (comp_shift dvar x)) (cren xi (comp_shift sigma d)).
Proof.
  intros D2 Px.
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
  destruct (teq_id_inv l U _ _ _ _ _ _ _ _ _ _ _ D2) as (RA2 & RP2 & _ & DP2 & HR2 & _).
  apply HR2 in Px; destruct Px as (_ & _ & S2 & _).
  assert (EP : releq (RP2 xi dvar) (RP xi sigma))
    by (apply (shifted_releq l U U_creg U_ext _ _ _ _ _ _ sigma RP RP2 xi dvar sigma Gr Gr' DP DP2);
        [apply ceenv_shift_dvar, cereg_shift, Gr | apply dcomp_id_l]).
  pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr)) as Gx.
  pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr')) as Gx'.
  refine (id_at_ext _ _ _ _ _ (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DP xi sigma) Gx Gx'))
            (id_at_mono _ _ _ _ EP (S2 xi dvar)) _ _ _ _).
  - apply comp_eq_refl.
  - apply comp_eq_ren, comp_eq_shift_dvar, creg_shift, Rd.
  - apply creg_ren, creg_shift, Rx.
  - apply creg_ren, creg_shift, Rd.
Qed.

(** At each renaming and stage, [c] has the heads of [d]. *)
Lemma glue_id_heads xi sigma : cid_heads (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma d)).
Proof.
  destruct (H sigma) as (x & R2 & D2 & Px & Ax).
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
  assert (Mcs : cmono (cren xi (comp_shift sigma c))) by apply creg_ren, creg_shift, Rc.
  assert (Mxs : cmono (cren xi (comp_shift dvar x))) by apply creg_ren, creg_shift, Rx.
  assert (Mds : cmono (cren xi (comp_shift sigma d))) by apply creg_ren, creg_shift, Rd.
  pose proof (glue_id_x sigma x R2 xi D2 Px) as Sx.
  apply (cid_heads_trans _ (cren xi (comp_shift dvar x))); [| exact (id_at_heads _ _ _ Mxs Mds Sx)].
  destruct Ax as [Ax | (e & N & Nx)].
  - exact (cid_heads_rcof _ _ (rcof_ren_shift xi sigma c x Rc Rx Ax)).
  - apply (cid_heads_neut _ _ (tm_ren xi e) Mcs Mxs).
    + exact (cneut_ren xi _ _ (cneut_id_cneut _ _ (cneu_id_cneut l U _ _ _ _ _ _ _ _ Rc N))).
    + exact (cneut_ren xi _ _ (cneut_id_cneut _ _ (cneu_id_cneut l U _ _ _ _ _ _ _ _ Rx Nx))).
Qed.

(** The heads [c] reads persist, as [d]'s do; a pair's cofibration is
    carried to a later stage up to the stages where it holds. *)
Lemma glue_id_cstab xi sigma : cstab (cren xi (comp_shift sigma c)).
Proof.
  intros s.
  assert (Mc1 : cmono (cren xi (comp_shift sigma c))) by apply creg_ren, creg_shift, Rc.
  destruct (glue_id_heads xi sigma) as (P & Q & N).
  (* [c] is a pair or a neutral there, as [d] is. *)
  assert (Hh : (exists cf, cidp (cren xi (comp_shift sigma c)) cf) \/
               (exists e, cneut (cren xi (comp_shift sigma c)) e)).
  { destruct (Sd xi sigma) as (_ & _ & [(cf & _ & L & _) | (e & Ne & _)]).
    - left; destruct (Q cf L) as (cf' & L' & _); exists cf'; exact L'.
    - right; exists e; exact (proj2 (N e) (cneut_id_cneut _ _ Ne)). }
  split; [| split].
  - intros X; destruct Hh as [(cf & L) | (e & Ne)];
      [destruct (cpart_cidp true _ _ Mc1 X L) | destruct (cinl_cneut _ Mc1 _ X Ne)].
  - intros X; destruct Hh as [(cf & L) | (e & Ne)];
      [destruct (cpart_cidp false _ _ Mc1 X L) | destruct (cinr_cneut _ Mc1 _ X Ne)].
  - intros cf X.
    destruct (P cf X) as (cfd & Xd & Ed).
    destruct (proj1 (Sd xi sigma) s) as (_ & _ & Hd).
    destruct (Hd cfd Xd) as (cf2 & X2 & E2).
    assert (Ed' : comp_eq (comp_shift s (cren xi (comp_shift sigma d))) (cren xi (comp_shift (dcomp s sigma) d)))
      by exact (comp_eq_sym _ _ (comp_eq_ren_shift_comp xi s sigma d Rd)).
    destruct (glue_id_heads xi (dcomp s sigma)) as (_ & Q2 & _).
    destruct (Q2 cf2 (cidp_ext _ _ _ Ed' X2)) as (cf3 & X3 & E3).
    exists cf3; split.
    + exact (cidp_ext _ _ _ (comp_eq_ren_shift_comp xi s sigma c Rc) X3).
    + intros tau; rewrite (E3 tau), (E2 tau), !Semantics.sat_csubst; symmetry; apply Ed.
Qed.

(** Where [d] reads a neutral at an identity type, so does [c]. *)
Lemma glue_id_neut xi sigma e :
  cneut_id (cren xi (comp_shift sigma d)) e -> cneut_id (cren xi (comp_shift sigma c)) e.
Proof.
  intros Nd.
  assert (Mcs : cmono (cren xi (comp_shift sigma c))) by apply creg_ren, creg_shift, Rc.
  assert (Mds : cmono (cren xi (comp_shift sigma d))) by apply creg_ren, creg_shift, Rd.
  destruct (H sigma) as (x & R2 & D2 & Px & Ax).
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
  pose proof (glue_id_x sigma x R2 xi D2 Px) as Sx.
  destruct Ax as [Ax | (e0 & N & _)].
  - pose proof (rcof_ren_shift xi sigma c x Rc Rx Ax) as Ac.
    assert (Nx : cneut_id (cren xi (comp_shift dvar x)) e).
    { pose proof (cneut_id_cneut _ _ Nd) as Nd'.
      destruct Sx as (_ & _ & [(cf & cf' & L & L' & _) | (e1 & N1 & N2)]).
      - destruct (cidp_cneut _ Mds _ _ L' Nd').
      - rewrite (cneut_unique _ Mds _ _ (cneut_id_cneut _ _ N2) Nd') in N1; exact N1. }
    destruct Nx as (m & A1 & b0 & b1 & r1 & d1 & E1).
    destruct (proj2 Ac m) as (m' & L); cbv beta in L; rewrite E1 in L.
    destruct (rle_ne_inv _ _ _ _ _ L) as (r2 & d2 & E2 & _).
    exists m', A1, b0, b1, r2, d2; exact E2.
  - pose proof (cneut_id_ren xi _ _ (cneu_id_cneut l U _ _ _ _ _ _ _ _ Rc N)) as Nc.
    destruct (glue_id_heads xi sigma) as (_ & _ & Nh).
    rewrite (cneut_unique _ Mcs _ _ (proj2 (Nh e) (cneut_id_cneut _ _ Nd)) (cneut_id_cneut _ _ Nc)).
    exact Nc.
Qed.

End Glue.
