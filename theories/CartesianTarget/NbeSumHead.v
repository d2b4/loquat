(** The heads a computation glued at a sum reads in C5's completeness
    model. Two computations have the same heads ([chead_eq]) when, at
    the identity stage, they are injections into the same part or the
    same neutral, and neither is an element of an identity type. Related
    computations at a sum have the same heads, and so do computations
    whose readings are cofinal there or that read the same neutral.
    Where a computation agrees at each stage with one related to the
    shift of a fixed related computation, it has, at each renaming and
    stage, the same heads as the fixed one, and the heads it reads
    persist. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeSigmaGlue.v
    (CartesianUniverses), its gluing at [Σ], whose header gives the
    sources. Departure: C4 has no sums. Gluing at a sum reads the head
    of the glued computation at the identity stage, which C4's types
    never do.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbePerCof NbeRegularRead NbeRenSumId NbeShiftSumId.
From Loquat.CartesianTarget Require Export NbeRbSum.

(** * Computations with the same heads *)

Definition chead_eq (c d : comp) : Prop :=
  (forall b, cpart b c <-> cpart b d) /\ (forall e, cneut c e <-> cneut d e) /\
  (forall cf, cidp c cf -> False).

Lemma cpart_cidp b c cf : cmono c -> cpart b c -> cidp c cf -> False.
Proof.
  intros Mc Hb (m' & p & E); destruct b; destruct Hb as (m & H); destruct (cmax c Mc m m') as [L L'];
    rewrite E in L'; [pose proof (is_rinl_le rle_order _ _ L H) as Q | pose proof (is_rinr_le rle_order _ _ L H) as Q];
    destruct (c (max m m') dvar); try discriminate; simpl in L'; contradiction.
Qed.

Lemma cpart_cneut b c e : cmono c -> cpart b c -> cneut c e -> False.
Proof. intros Mc X N; destruct b; [exact (cinl_cneut c Mc e X N) | exact (cinr_cneut c Mc e X N)]. Qed.

Lemma chead_eq_trans c d d' : chead_eq c d -> chead_eq d d' -> chead_eq c d'.
Proof.
  intros (P & N & I) (P' & N' & _); split; [| split].
  - intros b; rewrite P; apply P'.
  - intros e; rewrite N; apply N'.
  - exact I.
Qed.

(** Computations that read the same neutral. *)
Lemma chead_eq_neut c d e : cmono c -> cmono d -> cneut c e -> cneut d e -> chead_eq c d.
Proof.
  intros Mc Md Nc Nd; split; [| split].
  - intros b; split; intros X; [destruct (cpart_cneut _ _ _ Mc X Nc) | destruct (cpart_cneut _ _ _ Md X Nd)].
  - intros e'; split; intros X;
      [rewrite <- (cneut_unique c Mc _ _ Nc X); exact Nd | rewrite <- (cneut_unique d Md _ _ Nd X); exact Nc].
  - intros cf X; exact (cidp_cneut c Mc cf e X Nc).
Qed.

(** Computations related at a sum. *)
Lemma sum_at_heads RA RB c d : cmono c -> cmono d -> sum_at RA RB c d -> chead_eq c d.
Proof.
  intros Mc Md (_ & _ & [(L & L' & _) | [(L & L' & _) | (e & N & N')]]); [| | exact (chead_eq_neut _ _ _ Mc Md (cneut_sum_cneut _ _ N) (cneut_sum_cneut _ _ N'))].
  all: split; [| split]; [intros [|]; simpl; split; intros X | intros e; split; intros X | intros cf X].
  all: first [assumption
             | solve [destruct (cinl_cinr _ Mc L X)] | solve [destruct (cinl_cinr _ Md L' X)]
             | solve [destruct (cinl_cinr _ Mc X L)] | solve [destruct (cinl_cinr _ Md X L')]
             | solve [destruct (cinl_cneut _ Mc _ L X)] | solve [destruct (cinl_cneut _ Md _ L' X)]
             | solve [destruct (cinr_cneut _ Mc _ L X)] | solve [destruct (cinr_cneut _ Md _ L' X)]
             | solve [destruct (cpart_cidp true _ _ Mc L X)] | solve [destruct (cpart_cidp false _ _ Mc L X)]].
Qed.

(** Computations whose readings at the identity stage are cofinal. *)
Lemma chead_eq_rcof c d : cmono c -> cmono d -> rcof (fun m => c m dvar) (fun m => d m dvar) ->
  (forall cf, cidp c cf -> False) -> chead_eq c d.
Proof.
  intros Mc Md (F & G) I.
  assert (Hp : forall b c d, (forall m, exists m', rle (c m dvar) (d m' dvar)) -> cpart b c -> cpart b d).
  { intros [|] c1 d1 K (m & H); destruct (K m) as (m' & L); exists m';
      [exact (is_rinl_le rle_order _ _ L H) | exact (is_rinr_le rle_order _ _ L H)]. }
  assert (Hn : forall e c d, (forall m, exists m', rle (c m dvar) (d m' dvar)) -> cneut c e -> cneut d e).
  { intros e c1 d1 K (m & A & rho & delta & H); destruct (K m) as (m' & L); rewrite H in L.
    destruct (rle_ne_inv _ _ _ _ _ L) as (rho' & delta' & E & _); exists m', A, rho', delta'; exact E. }
  split; [| split; [| exact I]].
  - intros b; split; apply Hp; assumption.
  - intros e; split; apply Hn; assumption.
Qed.

(** The readings of [c] at [σ] cofinal with those of [x] at the
    identity stage are, under a renaming, the readings at the identity
    stage of the shifts. *)
Lemma rcof_req f g : (forall m, req (f m) (g m)) -> rcof f g.
Proof. intros E; split; intros m; exists m; apply E. Qed.

Lemma rcof_ren_shift xi sigma c x : creg c -> creg x -> rcof (fun m => c m sigma) (fun m => x m dvar) ->
  rcof (fun m => cren xi (comp_shift sigma c) m dvar) (fun m => cren xi (comp_shift dvar x) m dvar).
Proof.
  intros Rc Rx Ac; apply (rcof_ren xi (fun m => c m (dcomp dvar sigma)) (fun m => x m (dcomp dvar dvar))).
  refine (rcof_trans _ _ _ (rcof_req _ _ _) (rcof_trans _ _ _ Ac (rcof_req _ _ _))); intros m.
  - apply rrel_req, (proj2 Rc), dcomp_id_l.
  - apply rrel_req, (proj2 Rx), seq_sym, dcomp_id_l.
Qed.

(** * The heads of a computation glued at a sum *)

Section Glue.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

Variables (A B : ty) (rho : cenv) (delta : stage) (A' B' : ty) (rho' : cenv) (delta' : stage)
  (RA RB : (nat -> nat) -> stage -> crel) (R : crel) (c d : comp).

Hypothesis Gr : cereg rho.
Hypothesis Gr' : cereg rho'.
Hypothesis DA : forall xi sigma,
  teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma).
Hypothesis DB : forall xi sigma,
  teq_ l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    B' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RB xi sigma).
Hypothesis Rc : creg c.
Hypothesis Rd : creg d.
Hypothesis Sd : forall xi sigma, sum_at (RA xi sigma) (RB xi sigma)
  (cren xi (comp_shift sigma d)) (cren xi (comp_shift sigma d)).
Hypothesis H : forall sigma, exists x R',
  teq_ l U (TSum A B) (cenv_shift sigma rho) (dcomp sigma delta)
    (TSum A B) (cenv_shift sigma rho) (dcomp sigma delta) R' /\
  R' x (comp_shift sigma d) /\ cagree l U (TSum A B) (cenv_shift sigma rho) (dcomp sigma delta) c sigma x.

Lemma glue_sum_DX : forall b xi sigma,
  teq_ l U (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    (spart b A' B') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (spart b RA RB xi sigma).
Proof. intros [|] xi sigma; [apply DA | apply DB]. Qed.

(** A computation related to the shift of [d] at a derivation of the
    shifted sum to itself is related, at each renaming and at the
    identity stage, to the shift of [d] at the sum's own relations. *)
Lemma glue_sum_x sigma x R2 xi :
  teq_ l U (TSum A B) (cenv_shift sigma rho) (dcomp sigma delta)
    (TSum A B) (cenv_shift sigma rho) (dcomp sigma delta) R2 ->
  R2 x (comp_shift sigma d) ->
  sum_at (RA xi sigma) (RB xi sigma) (cren xi (comp_shift dvar x)) (cren xi (comp_shift sigma d)).
Proof.
  intros D2 Px.
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
  destruct (teq_sum_inv l U _ _ _ _ _ _ _ _ _ D2) as (RA2 & RB2 & DA2 & DB2 & HR2).
  apply HR2 in Px; destruct Px as (_ & _ & S2 & _).
  assert (EA : releq (RA2 xi dvar) (RA xi sigma))
    by exact (sum_part_releq l U U_creg U_ext true _ _ _ _ _ _ _ _ RA RB sigma RA2 xi Gr Gr' glue_sum_DX DA2).
  assert (EB : releq (RB2 xi dvar) (RB xi sigma))
    by exact (sum_part_releq l U U_creg U_ext false _ _ _ _ _ _ _ _ RA RB sigma RB2 xi Gr Gr' glue_sum_DX DB2).
  pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr)) as Gx.
  pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr')) as Gx'.
  refine (sum_at_ext _ _ _ _ _ _ (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA xi sigma) Gx Gx'))
            (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB xi sigma) Gx Gx'))
            (sum_at_mono _ _ _ _ _ _ EA EB (S2 xi dvar)) _ _ _ _).
  - apply comp_eq_refl.
  - apply comp_eq_ren, comp_eq_shift_dvar, creg_shift, Rd.
  - apply creg_ren, creg_shift, Rx.
  - apply creg_ren, creg_shift, Rd.
Qed.

(** At each renaming and stage, [c] has the heads of [d]. *)
Lemma glue_sum_heads xi sigma : chead_eq (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma d)).
Proof.
  destruct (H sigma) as (x & R2 & D2 & Px & Ax).
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
  assert (Mcs : cmono (cren xi (comp_shift sigma c))) by apply creg_ren, creg_shift, Rc.
  assert (Mxs : cmono (cren xi (comp_shift dvar x))) by apply creg_ren, creg_shift, Rx.
  assert (Mds : cmono (cren xi (comp_shift sigma d))) by apply creg_ren, creg_shift, Rd.
  pose proof (glue_sum_x sigma x R2 xi D2 Px) as Sx.
  apply (chead_eq_trans _ (cren xi (comp_shift dvar x))); [| exact (sum_at_heads _ _ _ _ Mxs Mds Sx)].
  destruct Ax as [Ax | (e & N & Nx)].
  - pose proof (rcof_ren_shift xi sigma c x Rc Rx Ax) as Ac.
    apply chead_eq_rcof; [exact Mcs | exact Mxs | exact Ac |].
    intros cf X.
    (* An element of an identity type is read by [x] too, which no
       computation related at a sum reads. *)
    destruct X as (m & p & E); destruct (proj1 Ac m) as (m' & L); rewrite E in L.
    destruct (cren xi (comp_shift dvar x) m' dvar) eqn:E'; try contradiction.
    destruct (sum_at_heads _ _ _ _ Mxs Mds Sx) as (_ & _ & I).
    apply (I c0); exists m', r; exact E'.
  - apply (chead_eq_neut _ _ (tm_ren xi e) Mcs Mxs).
    + exact (cneut_ren xi _ _ (cneut_sum_cneut _ _ (cneu_sum_cneut l U _ _ _ _ _ _ _ Rc N))).
    + exact (cneut_ren xi _ _ (cneut_sum_cneut _ _ (cneu_sum_cneut l U _ _ _ _ _ _ _ Rx Nx))).
Qed.

(** Where [d] reads a neutral at a sum, so does [c]. *)
Lemma glue_sum_neut xi sigma e :
  cneut_sum (cren xi (comp_shift sigma d)) e -> cneut_sum (cren xi (comp_shift sigma c)) e.
Proof.
  intros Nd.
  assert (Mcs : cmono (cren xi (comp_shift sigma c))) by apply creg_ren, creg_shift, Rc.
  assert (Mds : cmono (cren xi (comp_shift sigma d))) by apply creg_ren, creg_shift, Rd.
  destruct (H sigma) as (x & R2 & D2 & Px & Ax).
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
  pose proof (glue_sum_x sigma x R2 xi D2 Px) as Sx.
  destruct Ax as [Ax | (e0 & N & _)].
  - pose proof (rcof_ren_shift xi sigma c x Rc Rx Ax) as Ac.
    assert (Nx : cneut_sum (cren xi (comp_shift dvar x)) e).
    { pose proof (cneut_sum_cneut _ _ Nd) as Nd'.
      destruct Sx as (_ & _ & [(_ & L' & _) | [(_ & L' & _) | (e1 & N1 & N2)]]).
      - destruct (cinl_cneut _ Mds _ L' Nd').
      - destruct (cinr_cneut _ Mds _ L' Nd').
      - rewrite (cneut_unique _ Mds _ _ (cneut_sum_cneut _ _ N2) Nd') in N1; exact N1. }
    destruct Nx as (m & A1 & B1 & r1 & d1 & E1).
    destruct (proj2 Ac m) as (m' & L); cbv beta in L; rewrite E1 in L.
    destruct (rle_ne_inv _ _ _ _ _ L) as (r2 & d2 & E2 & _).
    exists m', A1, B1, r2, d2; exact E2.
  - pose proof (cneut_sum_ren xi _ _ (cneu_sum_cneut l U _ _ _ _ _ _ _ Rc N)) as Nc.
    destruct (glue_sum_heads xi sigma) as (_ & Nh & _).
    rewrite (cneut_unique _ Mcs _ _ (proj2 (Nh e) (cneut_sum_cneut _ _ Nd)) (cneut_sum_cneut _ _ Nc)).
    exact Nc.
Qed.

(** The heads [c] reads persist, as [d]'s do. *)
Lemma glue_sum_cstab xi sigma : cstab (cren xi (comp_shift sigma c)).
Proof.
  intros s.
  destruct (glue_sum_heads xi sigma) as (P & _ & I).
  destruct (glue_sum_heads xi (dcomp s sigma)) as (P2 & _ & _).
  destruct (Sd xi sigma) as (Sds & _).
  destruct (Sds s) as (Hl & Hr & _).
  assert (Ec : comp_eq (cren xi (comp_shift (dcomp s sigma) c)) (comp_shift s (cren xi (comp_shift sigma c))))
    by exact (comp_eq_ren_shift_comp xi s sigma c Rc).
  assert (Ed : comp_eq (comp_shift s (cren xi (comp_shift sigma d))) (cren xi (comp_shift (dcomp s sigma) d)))
    by exact (comp_eq_sym _ _ (comp_eq_ren_shift_comp xi s sigma d Rd)).
  split; [| split].
  - intros X; apply (cinl_ext _ _ Ec), (proj2 (P2 true)), (cinl_ext _ _ Ed), Hl, (proj1 (P true)), X.
  - intros X; apply (cinr_ext _ _ Ec), (proj2 (P2 false)), (cinr_ext _ _ Ed), Hr, (proj1 (P false)), X.
  - intros cf X; destruct (I cf X).
Qed.

End Glue.
