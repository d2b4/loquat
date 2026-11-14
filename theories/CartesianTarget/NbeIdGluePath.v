(** The paths of a computation glued at an identity type in C5's
    completeness model. Where the fixed related computation is a pair,
    the glued one's path is related to the fixed one's at the path type,
    by gluing there: at each later stage the glued computation agrees
    with one related to the fixed one's shift, whose path is related to
    the fixed one's path there. With the heads of NbeIdHead.v, the two
    computations meet the clause [id_at] at each renaming and stage. A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following NbeSumGlue.v's [glue_sum_out], the
    payloads of a computation glued at a sum, after C4's NbeSigmaGlue.v
    (CartesianUniverses), whose header gives the sources. Departure: C4
    has no identity types. A pair's path takes the place of an
    injection's payload, and the path type the place of the part.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeShiftSumId NbeSumHead.
From Loquat.CartesianTarget Require Export NbeIdHead.

(** * Paths *)

(** Computations related at an identity type, one of which is a pair,
    are both pairs with related paths. *)
Lemma id_at_path RP c c' cf : id_at RP c c' -> cmono c -> cmono c' -> cidp c' cf ->
  (exists cf0, cidp c cf0 /\ cof_iff cf0 cf) /\ RP (cidpath c) (cidpath c').
Proof.
  intros (_ & _ & [(cf1 & cf2 & L & L' & E & Hp) | (e & N & N')]) Mc Mc' X.
  - rewrite (cidp_unique c' Mc' _ _ X L'); split; [exists cf1; split; [exact L | exact E] | exact Hp].
  - destruct (cidp_cneut c' Mc' cf e X (cneut_id_cneut _ _ N')).
Qed.

(** The paths of cofinal readings are cofinal. *)
Lemma rcof_idpath f g : rcof f g ->
  rcof (fun m => vidpath (fun _ => f m) dvar) (fun m => vidpath (fun _ => g m) dvar).
Proof.
  assert (O : forall a b, rle a b -> rle (vidpath (fun _ => a) dvar) (vidpath (fun _ => b) dvar))
    by (intros a b L; unfold vidpath; destruct a, b; simpl in *;
          first [exact I | exact (proj2 L) | assumption | contradiction | reflexivity | discriminate
                | apply rle_refl]).
  intros (F & G); split; intros m; [destruct (F m) as (m' & L) | destruct (G m) as (m' & L)];
    exists m'; apply O, L.
Qed.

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
Hypothesis GP : forall xi sigma,
  cglue_at l U (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    (RP xi sigma).
Hypothesis Rc : creg c.
Hypothesis Rd : creg d.
Hypothesis Sd : forall xi sigma, id_at (RP xi sigma)
  (cren xi (comp_shift sigma d)) (cren xi (comp_shift sigma d)).
Hypothesis H : forall sigma, exists x R',
  teq_ l U (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta)
    (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) R' /\
  R' x (comp_shift sigma d) /\ cagree l U (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) c sigma x.

(** Where [d] is a pair, the paths of [c] and [d] are related at the
    path type. *)
Lemma glue_id_path xi sigma cf : cidp (cren xi (comp_shift sigma d)) cf ->
  RP xi sigma (cidpath (cren xi (comp_shift sigma c))) (cidpath (cren xi (comp_shift sigma d))).
Proof.
  intros Pd.
  assert (Mds : cmono (cren xi (comp_shift sigma d))) by apply creg_ren, creg_shift, Rd.
  apply (GP xi sigma); [apply creg_idpath, creg_ren, creg_shift, Rc
                       | exact (proj2 (id_at_path _ _ _ _ (Sd xi sigma) Mds Mds Pd)) |].
  intros tau.
  destruct (H (dcomp tau sigma)) as (x & R2 & D2 & Px & Ax).
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
  destruct (teq_id_inv l U _ _ _ _ _ _ _ _ _ _ _ D2) as (RA2 & RP2 & _ & DP2 & _).
  assert (EP : releq (RP2 xi dvar) (RP xi (dcomp tau sigma)))
    by (apply (shifted_releq l U U_creg U_ext _ _ _ _ _ _ (dcomp tau sigma) RP RP2 xi dvar (dcomp tau sigma)
                 Gr Gr' DP DP2); [apply ceenv_shift_dvar, cereg_shift, Gr | apply dcomp_id_l]).
  pose proof (glue_id_x l U U_creg U_ext _ _ _ _ _ _ _ _ _ _ RP d Gr Gr' DP Rd
                (dcomp tau sigma) x R2 xi D2 Px) as Sx.
  assert (Ed : comp_eq (comp_shift tau (cren xi (comp_shift sigma d)))
                 (cren xi (comp_shift (dcomp tau sigma) d)))
    by exact (comp_eq_sym _ _ (comp_eq_ren_shift_comp xi tau sigma d Rd)).
  assert (Pdt : exists cf', cidp (cren xi (comp_shift (dcomp tau sigma) d)) cf').
  { destruct (proj1 (Sd xi sigma) tau) as (_ & _ & Hd).
    destruct (Hd cf Pd) as (cf2 & X2 & _); exists cf2; exact (cidp_ext _ _ _ Ed X2). }
  destruct Pdt as (cft & Pdt).
  assert (Mxs : cmono (cren xi (comp_shift dvar x))) by apply creg_ren, creg_shift, Rx.
  assert (Mdt : cmono (cren xi (comp_shift (dcomp tau sigma) d))) by apply creg_ren, creg_shift, Rd.
  pose proof (proj2 (id_at_path _ _ _ _ Sx Mxs Mdt Pdt)) as Pxd.
  assert (G0 : cereg (cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp tau sigma) rho))))
    by apply cereg_ren, cereg_shift, cereg_shift, Gr.
  assert (G0' : cereg (cenv_shift tau (cenv_ren xi (cenv_shift sigma rho))))
    by apply cereg_shift, cereg_ren, cereg_shift, Gr.
  assert (E0 : ceenv (cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp tau sigma) rho)))
                 (cenv_shift tau (cenv_ren xi (cenv_shift sigma rho))))
    by exact (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_shift_dvar _ (cereg_shift _ _ Gr)))
                (ceenv_ren_shift xi tau sigma rho Gr)).
  assert (S0 : seq (dcomp dvar (dcomp (dcomp tau sigma) delta)) (dcomp tau (dcomp sigma delta)))
    by exact (seq_trans _ _ _ (dcomp_id_l _) (dcomp_assoc tau sigma delta)).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DP2 xi dvar) G0 G0) as (Mv & X).
  exists (cidpath (cren xi (comp_shift dvar x))), (RP2 xi dvar).
  split; [apply Mv; first [exact G0' | exact E0 | exact S0] |].
  split.
  - refine (X _ _ _ _ (proj2 (EP _ _) Pxd) _ _ _ _).
    + apply comp_eq_refl.
    + exact (comp_eq_idpath _ _ (comp_eq_ren_shift_comp xi tau sigma d Rd)).
    + apply creg_idpath, creg_ren, creg_shift, Rx.
    + apply creg_shift, creg_idpath, creg_ren, creg_shift, Rd.
  - destruct Ax as [Ax | (e & N & _)].
    + left.
      refine (rcof_idpath _ _ (rcof_ren xi _ _ (rcof_trans _ _ _ Ax (rcof_req _ _ _)))).
      intros m; first [apply req_refl | apply rrel_req, (proj2 Rx), seq_sym, dcomp_id_l].
    + exfalso.
      destruct (glue_id_heads l U U_creg U_ext _ _ _ _ _ _ _ _ _ _ RP c d Gr Gr' DP Rc Rd H xi (dcomp tau sigma))
        as (_ & Q & _).
      destruct (Q cft Pdt) as (cf3 & X3 & _).
      exact (cidp_cneut _ ltac:(apply creg_ren, creg_shift, Rc) _ _ X3
               (cneut_ren xi _ _ (cneut_id_cneut _ _ (cneu_id_cneut l U _ _ _ _ _ _ _ _ Rc N)))).
Qed.

(** The clause [id_at] of [c] and [d], at each renaming and stage. *)
Lemma glue_id_at xi sigma :
  id_at (RP xi sigma) (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma d)).
Proof.
  split; [exact (glue_id_cstab l U U_creg U_ext _ _ _ _ _ _ _ _ _ _ RP c d Gr Gr' DP Rc Rd Sd H xi sigma) |].
  split; [exact (proj1 (Sd xi sigma)) |].
  destruct (glue_id_heads l U U_creg U_ext _ _ _ _ _ _ _ _ _ _ RP c d Gr Gr' DP Rc Rd H xi sigma)
    as (_ & Q & _).
  destruct (Sd xi sigma) as (_ & _ & [(cf & _ & L & _) | (e & Ne & _)]).
  - destruct (Q cf L) as (cf0 & L0 & E0).
    left; exists cf0, cf; split; [exact L0 | split; [exact L | split; [exact E0 | exact (glue_id_path xi sigma cf L)]]].
  - right; exists e; split; [| exact Ne].
    exact (glue_id_neut l U U_creg U_ext _ _ _ _ _ _ _ _ _ _ RP c d Gr Gr' DP Rc Rd H xi sigma e Ne).
Qed.

End Glue.

(** * Examples *)

(** The path of a pair is the path it holds. *)
Example vidpath_pair cf p : vidpath (fun _ => RIdPair cf p) dvar = p.
Proof. reflexivity. Qed.
